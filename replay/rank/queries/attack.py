"""Reproduce the fixed two-position attack using the original comparator and indices."""
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys

RANK_RUN = Path(__file__).resolve().parents[1]
CONTROLS = RANK_RUN / "controls"
NORMAL = RANK_RUN / "index" / "rank_index.py"
SWAPPED = CONTROLS / "swapped_index.py"


def compare_process(candidate):
    proc = subprocess.run(
        [sys.executable, "-OB" if sys.flags.optimize else "-B",
         str(CONTROLS / "compare.py"), str(candidate)],
        cwd=RANK_RUN, capture_output=True,
    )
    rows = [json.loads(line) for line in proc.stdout.splitlines()]
    result = {
        "candidate": candidate.relative_to(RANK_RUN).as_posix(),
        "exit": proc.returncode,
        "stdout_sha256": hashlib.sha256(proc.stdout).hexdigest(),
        "stderr": proc.stderr.decode("utf-8"),
        "total": next((row for row in rows if row["event"] == "total"), {}),
        "mismatches": [row for row in rows if row["event"] == "mismatch"],
    }
    if candidate == SWAPPED:
        result["matches_saved_swapped_jsonl"] = (
            proc.stdout == (CONTROLS / "swapped.jsonl").read_bytes()
        )
    return result


def observe(index, query, position, faces, canonical):
    rank = index["rank"](*query, faces)
    triangles = index["unrank"](*query, position)
    rank_of_unrank = index["rank"](*query, triangles)
    unrank_of_rank = index["unrank"](*query, rank)
    return {
        "rank": rank, "unrank": triangles,
        "rank_matches": type(rank) is int and rank == position,
        "unrank_matches": canonical(triangles) == faces,
        "rank_of_unrank": rank_of_unrank, "unrank_of_rank": unrank_of_rank,
        "rank_roundtrip_matches": type(rank_of_unrank) is int and rank_of_unrank == position,
        "coordinate_roundtrip_matches": canonical(unrank_of_rank) == faces,
    }


def run():
    # compare.py imports truth, and swapped_index imports its own small_index.
    sys.path.insert(0, str(CONTROLS))
    try:
        compare = runpy.run_path(str(CONTROLS / "compare.py"))
        swapped = runpy.run_path(str(SWAPPED))
    finally:
        sys.path.pop(0)
    normal = runpy.run_path(str(NORMAL))
    canonical = compare["canonical"]  # preserves repeated faces and coordinate types
    caps = (2, 2, 2)
    query = (caps, caps, ())
    items = next(items for bottom, top, order, items in compare["groups"]()
                 if (bottom, top, order) == query)
    cases = []
    ok = [word for word, _ in items[:2]] == ["BBTT", "BTBT"]
    for i, (word, faces) in enumerate(items[:2]):
        actual = observe(normal, query, i, faces, canonical)
        mutant = observe(swapped, query, i, faces, canonical)
        transposed = (type(mutant["rank"]) is int and mutant["rank"] == 1 - i
                      and canonical(mutant["unrank"]) == items[1 - i][1])
        passed = (actual["rank_matches"] and actual["unrank_matches"]
                  and not mutant["rank_matches"] and not mutant["unrank_matches"]
                  and transposed
                  and all(v["rank_roundtrip_matches"] and v["coordinate_roundtrip_matches"]
                          for v in (actual, mutant)))
        cases.append({"expected_rank": i, "word": word, "expected_triangles": faces,
                      "normal": actual, "swapped": mutant,
                      "swapped_matches_other_position": transposed, "ok": passed})
        ok = ok and passed

    comparators = {"normal": compare_process(NORMAL), "swapped": compare_process(SWAPPED)}
    ordinary = comparators["normal"]
    attack = comparators["swapped"]
    detected = sorted((row["position"], row["check"]) for row in attack["mismatches"])
    expected = [(i, check) for i in (0, 1) for check in ("rank", "rank_reordered", "unrank")]
    ok = (ok and ordinary["exit"] == 0 and not ordinary["mismatches"]
          and ordinary["total"].get("coverage_ok") is True
          and attack["exit"] == 1 and detected == expected
          and attack["total"].get("coverage_ok") is True
          and attack["matches_saved_swapped_jsonl"])
    return {"ok": ok, "bottom": caps, "top": caps, "order": (),
            "cases": cases, "comparators": comparators}


if __name__ == "__main__":
    data = run()
    print(json.dumps(data, ensure_ascii=False, indent=2))
    sys.exit(0 if data["ok"] else 1)

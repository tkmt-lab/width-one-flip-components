"""Compare the five archived rank tables with the fixed per-shape measurements."""
import argparse
from collections import Counter
from itertools import groupby
from math import comb
import hashlib
import json
import os
import runpy
from pathlib import Path
import re
import sys


BASE = Path(__file__).resolve().parent
SHAPES = ("2x2", "2x3", "3x2", "3x3")
VOLUME = ("tables", "groups", "empty", "unique", "multiple", "partitions", "valid_ranks")
QUERIES = ("count", "rank", "unrank", "prev", "prev_some", "prev_none",
           "next", "next_some", "next_none", "reverse_prev", "reverse_next")
LABELS = {
    "minus_one": "順位 −1", "upper_empty": "順位 N（空群の0）",
    "upper_nonempty": "順位 N（非空群）", "other_order": "同盤・容量適合・別指定",
    "over_capacity": "同盤・容量違反", "outside_board": "盤外座標",
    "missing_face": "欠面", "duplicate_extra": "重複面を追加",
    "duplicate_replaced": "面数を保つ重複",
}


def check(ok, label):
    if not ok:
        raise ValueError(label)


def distinct(pairs):
    result = {}
    for key, value in pairs:
        check(key not in result, f"duplicate key {key}")
        result[key] = value
    return result


def keys(data, expected):
    check(isinstance(data, dict) and data.keys() == set(expected),
          f"expected fields {sorted(expected)}")


def bounded(n, maximum):
    check(type(n) is int and 0 <= n <= maximum, "count outside the finite domain")


def read_counts(raw):
    data = json.loads(raw, object_pairs_hook=distinct)
    keys(data, ("positive", "negative"))
    pos, neg = data["positive"], data["negative"]
    keys(pos, ("shapes", "truth_sha256", "truth_bytes"))
    keys(neg, ("by_shape", "failures"))
    keys(pos["shapes"], SHAPES)
    keys(neg["by_shape"], SHAPES)
    check(neg["failures"] == [], "negative query failures")
    check(pos["truth_sha256"] == "caecb3a0feef6f061308bc8a2863a551d53a10cb58dfa016bbfb291f0d6e8af1"
          and pos["truth_bytes"] == 469810, "coordinate catalog identity")

    for shape in SHAPES:
        m, n = map(int, shape.split("x"))
        boards = 2 ** (m + n + 2)
        group_bound = boards * comb(m + n - 2, m - 1)
        query_bound = group_bound * comb(m + n, m)
        c = pos["shapes"][shape]
        keys(c, (*VOLUME, *QUERIES, *(k + "_bad" for k in QUERIES)))
        for key, value in c.items():
            bounded(value, query_bound)
        bounded(c["groups"], group_bound)
        check(c["tables"] == boards and c["tables"] <= c["groups"], "board coverage")
        check(c["groups"] == c["empty"] + c["unique"] + c["multiple"], "group coverage")
        members = c["partitions"]
        nonempty = c["unique"] + c["multiple"]
        check(members >= c["unique"] + 2 * c["multiple"], "group sizes")
        check(members == c["valid_ranks"], "rank domain")
        targets = {"count": c["groups"], "rank": members, "unrank": members}
        for direction in ("prev", "next"):
            targets[direction] = members
            targets[direction + "_none"] = nonempty
            targets[direction + "_some"] = targets["reverse_" + direction] = members - nonempty
        for k in QUERIES:
            check(c[k] == targets[k] and c[k + "_bad"] == 0, f"{shape} {k}")
        rejected = neg["by_shape"][shape]
        keys(rejected, LABELS)
        for case, entries in rejected.items():
            expected = ("unrank",) if case in ("minus_one", "upper_empty", "upper_nonempty") else ("rank", "neighbors")
            keys(entries, expected)
            for counts in entries.values():
                keys(counts, ("attempted", "rejected"))
                for value in counts.values():
                    bounded(value, query_bound)
                check(counts["attempted"] == counts["rejected"], f"{shape} {case} rejection")
    return pos["shapes"], neg["by_shape"]


def rows(shapes, rejected):
    boards = [(name.replace("x", "×"), Counter(shapes[name])) for name in SHAPES]
    boards.append(("合計", sum((v for _, v in boards), Counter())))
    def ratios(c, names):
        return tuple(f"{c[k + '_bad']}/{c[k]}" for k in names)

    yield [("底×上", "容量表", "指定", "空群", "唯一解群", "複数解群", "適合分割", "有効順位"),
           *((s, *(str(c[k]) for k in VOLUME)) for s, c in boards)]
    yield [("底×上", "count", "rank", "unrank"),
           *((s, *ratios(c, QUERIES[:3])) for s, c in boards)]
    yield [("底×上", "直前 全部", "隣あり", "None", "直後 全部", "隣あり", "None"),
           *((s, *ratios(c, QUERIES[3:9])) for s, c in boards)]
    yield [("底×上", "直前の直後", "直後の直前", "両向き計"),
           *((s, *ratios(c, QUERIES[9:]),
              f"{c['reverse_prev_bad'] + c['reverse_next_bad']}/{c['reverse_prev'] + c['reverse_next']}")
             for s, c in boards)]
    result = [("入力", "入口", *(s for s, _ in boards))]
    for key, label in LABELS.items():
        for entry in rejected[SHAPES[0]][key]:
            counts = [Counter(rejected[s][key][entry]) for s in SHAPES]
            counts.append(sum(counts, Counter()))
            result.append((label, entry, *(f"{c['rejected']}/{c['attempted']}" for c in counts)))
    yield result


def compare_queries(shapes, rejected):
    # compare.py is launched twice by the transcription of the transposition test.
    os.environ["PYTHONOPTIMIZE"] = str(sys.flags.optimize)
    tables = BASE / "queries"
    positives = runpy.run_path(str(tables / "positive.py"))["run"]()
    negatives = runpy.run_path(str(tables / "negative.py"))["run"]()
    check(positives["shapes"] == shapes and positives["truth_bytes"] == 469810 and
          positives["truth_sha256"] == "caecb3a0feef6f061308bc8a2863a551d53a10cb58dfa016bbfb291f0d6e8af1",
          "live positive queries differ from the frozen measurements")
    check(negatives == {"by_shape": rejected, "failures": []},
          "live negative queries differ from the frozen measurements")
    attack = runpy.run_path(str(tables / "attack.py"))["run"]()
    payload = (json.dumps(attack, ensure_ascii=False, indent=2) + "\n").encode()
    check(attack["ok"] and hashlib.sha256(payload).hexdigest() ==
          "92b67f3ac546b6a358604d467e7c3ac7e0a91dcaba9d96881e133a020536b0c4",
          "rank transposition differs from the frozen result")
    return positives["shapes"], negatives["by_shape"], attack["comparators"]


def render(lines, measurements):
    """Keep the explanatory paragraphs and fill all five blocks from live queries."""
    blocks = iter(measurements)
    output = []
    for is_table, group in groupby(lines, lambda line: line.startswith("|")):
        if not is_table:
            output.extend(group)
            continue
        cells = next(blocks)
        separator = ("---",) + ("---:",) * (len(cells[0]) - 1)
        output.extend("| " + " | ".join(row) + " |" for row in (cells[0], separator, *cells[1:]))
    check(next(blocks, None) is None, "missing table block")
    return ("\n".join(output) + "\n").encode("utf-8")


def run(destination):
    check(not destination.exists(), "output already exists")
    raw = (BASE / "checks.json").read_bytes()
    shapes, rejected = read_counts(raw)
    check(hashlib.sha256(raw).hexdigest() ==
          "7642b11404dad6531166cd4fbb0d506ed7a11d67506f8e2c01ca05c46a0b8d7b",
          "checks.json SHA-256")
    lines = (BASE / "TABLES.md").read_text(encoding="utf-8").splitlines()
    tables = [list(block) for is_table, block in groupby(lines, lambda line: line.startswith("|")) if is_table]
    computed = list(rows(shapes, rejected))
    check(len(tables) == len(computed), "expected all five tables")
    for i, (table, expected) in enumerate(zip(tables, computed)):
        cells = [tuple(s.strip() for s in line.strip("|").split("|")) for line in table]
        check(len(cells) == len(expected) + 1, f"table {i + 1} row coverage")
        check(cells[1] == ("---",) + ("---:",) * (len(expected[0]) - 1), "separator")
        key_size = 2 if i == 4 else 1
        registered = {r[:key_size] for r in expected[1:]}
        seen = set()
        for row in cells[2:]:
            name = row[:key_size]
            check(name in registered and name not in seen, f"table {i + 1} unregistered or repeated row")
            seen.add(name)
            check(len(row) == len(expected[0]), "wrong column count")
            for cell in row[key_size:]:
                pattern = r"[0-9]+" if i == 0 else r"[0-9]+/[0-9]+"
                check(re.fullmatch(pattern, cell) is not None, "invalid measurement")
                values = [int(s) for s in cell.split("/")]
                # At most 576 boards, six orders per board, twenty words per order.
                for value in values:
                    bounded(value, 576 * 6 * 20)
                if len(values) == 2:
                    check(values[0] <= values[1], "numerator exceeds denominator")
        check(seen == registered, "missing row")
        check(cells[:1] + cells[2:] == expected, f"table {i + 1} header or cell mismatch")
    measured, refusals, comparisons = compare_queries(shapes, rejected)
    data = render(lines, rows(measured, refusals))
    check(data == (BASE / "TABLES.md").read_bytes(), "live rank tables differ")
    destination.mkdir(parents=True)
    (destination / "TABLES.md").write_bytes(data)
    print(f"{hashlib.sha256(data).hexdigest()}  TABLES.md (5 tables)")
    totals = Counter()
    for counts in measured.values():
        totals.update(counts)
    reverse = totals["reverse_prev"] + totals["reverse_next"]
    normal = comparisons["normal"]
    swapped = comparisons["swapped"]
    print(f"rank tables={len(tables)} shapes={len(measured)} capacity_tables={totals['tables']} "
          f"groups={totals['groups']} members={totals['partitions']} reverse_queries={reverse}")
    print(f"rank/unrank={totals['rank']}/{totals['unrank']} "
          f"comparison_exits={normal['exit']},{swapped['exit']} "
          f"transposed_mismatches={len(swapped['mismatches'])}")


if __name__ == "__main__":
    try:
        parser = argparse.ArgumentParser(description=__doc__)
        parser.add_argument("output", type=Path)
        run(parser.parse_args().output)
    except (OSError, ValueError, TypeError, KeyError) as error:
        sys.exit(str(error))

"""Verify the distribution, rerun the finite checks and compare the article."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
SHAPES = ("2×2", "2×3", "3×2", "3×3", "合計")


def require(ok, why):
    if not ok:
        raise ValueError(why)


def unique(items):
    result = {}
    for key, value in items:
        require(key not in result, f"duplicate key {key}")
        result[key] = value
    return result


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def number(raw):
    require(re.fullmatch(r"0|[1-9][0-9]*|[1-9][0-9]{0,2}(?:,[0-9]{3})+", raw),
            f"invalid integer {raw}")
    return int(raw.replace(",", ""))


def read_table(path, columns, orders=False):
    lines = path.read_text().splitlines()
    header = "| " + " | ".join(columns.split()) + " |"
    header = header.replace("$m$×$n$", "$m$ × $n$")
    require(lines.count(header) == 1, f"missing or duplicate columns {path}")
    i = lines.index(header)
    rule = lines[i+1].strip("|").split("|")
    require(len(rule) == len(columns.split()) and
            all(re.fullmatch(r":?-+:?", x.strip()) for x in rule), "separator")
    rows = []
    for line in lines[i+2:]:
        if not line.strip():
            break
        require(line.startswith("|") and line.endswith("|"), "malformed row")
        key, *fields = [s.strip() for s in line[1:-1].split("|")]
        key = key.replace(" ", "")
        require(key in SHAPES and len(fields)+1 == len(rule), "unregistered row or column")
        values = [number(s) for s in fields]
        if len(values) == 7:
            require(values[-1] == values[-2], "members and ranks disagree")
            values.pop()
        rows.append((key, values))
    return validate(rows, orders)


def validate(rows, orders):
    table = unique(rows)
    require(tuple(table) == SHAPES, "empty, incomplete or reordered table")
    for key in SHAPES[:-1]:
        m, n = map(int, key.split("×"))
        size = math.comb(m+n, m)
        if orders:
            t, q, e, s, u, v = table[key]
            require(t == 2**(m+n+2) and t <= q <= t*math.comb(m+n-2, m-1)
                    and q == e+s+u and s+2*u <= v <= min(s+size*u, t*size),
                    f"order counts out of range {key}")
        else:
            t, q, r, a, b = table[key]
            require(t == n**(m+1)*m**(n+1) and r <= q <= t*size**2
                    and a <= q and b <= r, f"pair counts out of range {key}")
    require(table["合計"] == list(map(sum, zip(*(table[k] for k in SHAPES[:-1])))),
            "wrong column totals")
    return table


def tabular(table, heading):
    rows = [r"\begin{tabular}{l" + "r"*len(table["合計"]) + "}", r"\toprule",
            heading + r" \\", r"\midrule"]
    for key, row in table.items():
        label = "$" + key.replace("×", r"\times ") + "$"
        if key == "合計":
            rows.append(r"\midrule")
            label = "Total"
        rows.append(" & ".join([label] + [f"{x:,}" for x in row]) + r" \\")
    return "\n".join(rows + [r"\bottomrule", r"\end{tabular}"])


def passages(p, q):
    t, total, reach, _, _ = p["合計"]
    boards, orders, _, _, _, members = q["合計"]
    return {
        "pairs": f"Across {t:,} capacity assignments we checked reachability on {total:,} ordered pairs of admissible triangulations, including self-pairs.\n"
                 f"We checked distances on the {reach:,} reachable ordered pairs.",
        "P": tabular(p, r"Shape & Assignments & Ordered pairs & Reachable & Reach errors & Distance errors"),
        "orders": f"For {boards:,} capacity assignments we checked feasibility and counts for {orders:,} prescribed orders, including those with empty classes.\n"
                  f"We checked both neighbors, rank and inverse rank on {members:,} member inputs.",
        "DK": tabular(q, r"Shape & Assignments & Orders & Empty & Singleton & Multiple & Members"),
    }


def inspect_tex(key, actual):
    """Reject malformed sections before comparing their printed text."""
    if key in ("pairs", "orders"):
        nums = re.findall(r"[0-9][0-9,]*", actual)
        t, q, v = map(number, nums)
        if key == "pairs":
            valid = 0 < t <= 4*3**8 and 0 < v <= q <= t*math.comb(6, 3)**2
        else:
            valid = 0 < t <= 4*2**8 and t <= q <= 6*t and 0 < v <= t*math.comb(6, 3)
        require(valid,
                f"{key} invalid denominators")
        return
    orders = key == "DK"
    lines = actual.splitlines()
    require(len(lines) == 12 and lines[3] == lines[8] == r"\midrule",
            f"{key} unexpected table structure")
    labels = {("$" + k.replace("×", r"\times ") + "$"): k for k in SHAPES[:-1]}
    labels["Total"] = "合計"
    rows = []
    for line in lines[4:8]+lines[9:10]:
        require(line.endswith(r" \\"), f"{key} missing row delimiter")
        label, *fields = line[:-3].split(" & ")
        require(label in labels and len(fields) == 5+int(orders), f"{key} invalid cells")
        rows.append((labels[label], [number(x) for x in fields]))
    validate(rows, orders)


def layout_check(path, expected):
    """Read Poppler's -layout output independently of TeX boundaries."""
    text = path.read_text()
    require("??" not in text and "\ufffd" not in text, "unresolved PDF text")
    lines = [" ".join(line.split()) for line in text.splitlines()]
    flat = " ".join(text.split())
    for key in ("pairs", "orders"):
        require(flat.count(" ".join(expected[key].split())) == 1, f"PDF {key} text")
    for key in ("P", "DK"):
        # The header and all five rows must be consecutive and have their units.
        block = [line[:-3].replace(" & ", " ").replace("$", "").replace(r"\times ", "×")
                 for line in expected[key].splitlines() if line.endswith(r" \\")]
        require(len(block) == 6 and lines.count(block[0]) == 1, f"PDF {key} header")
        start = lines.index(block[0])
        require(lines[start:start+6] == block, f"PDF {key} rows or columns")
    print("PDF layout 55 cells and 6 denominators match")


def load_json(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)


def inventory():
    rows = []
    for line in (ROOT / "MANIFEST.sha256").read_text().splitlines():
        item = re.fullmatch(r"([a-f0-9]{64})  ([.a-zA-Z0-9_/-]+)", line)
        require(item, "invalid manifest line")
        value, name = item.groups()
        rows.append((name, value))
    hashes = unique(rows)
    require("changes.md" in hashes, "missing changes.md in manifest")
    files = {}
    for path in ROOT.rglob("*"):
        rel = path.relative_to(ROOT)
        if rel.parts[0] == ".git" or rel.as_posix() == "MANIFEST.sha256":
            continue
        require(not path.is_symlink(), "symlink in distribution")
        if not path.is_dir():
            require(path.is_file(), "unexpected file type")
            files[rel.as_posix()] = path
    require(hashes.keys() == files.keys(), "missing or unregistered files")
    require(list(hashes) == sorted(files), "manifest order")
    provenance = load_json(ROOT / "PROVENANCE.json")
    require(provenance["files"] == sorted(set(files) - {"PROVENANCE.json"}),
            "unregistered distribution entry")
    lean_inputs = {name: hashes[name] for name in files
                   if name.startswith("formal/") and name.endswith(".lean")}
    for name in ("formal/verify.sh", "formal/lean-toolchain"):
        lean_inputs[name] = hashes[name]
    require(provenance.get("lean_inputs_sha256") == lean_inputs,
            "Lean inputs differ from type-check record")
    return hashes, files


def source_tables(root):
    p = read_table(root / "legacy/TABLES.md",
                   "$m$×$n$ 容量表 許容分割の順序対 到達対 到達性の不一致（対） 距離の不一致（到達対）")
    q = read_table(root / "rank/TABLES.md",
                   "底×上 容量表 指定 空群 唯一解群 複数解群 適合分割 有効順位", True)
    return p, q


def markdown(p, q):
    result = ["# Finite coordinate checks", "",
              "Rows give bottom × top interval counts. The last row sums each column.", "",
              "## P", "",
              "Ordered pairs include self-pairs. Distance errors use reachable pairs only.", ""]
    for table, header in ((p, "Assignments | Ordered pairs | Reachable | Reach errors | Distance errors"),
                          (q, "Assignments | Orders | Empty | Singleton | Multiple | Members")):
        if table is q:
            result.extend(["", "## D, C, H and K", "",
                           "Orders include empty classes. Members also count valid ranks.", ""])
        result.extend([f"| Shape | {header} |", "|---|" + "---:|" * len(table["合計"])])
        for shape, cells in table.items():
            name = "Total" if shape == "合計" else shape
            result.append(f"| {name} | " + " | ".join(f"{x:,}" for x in cells) + " |")
    return "\n".join(result) + "\n"


def check_tex(tex, expected):
    tags = re.findall(r"^% (begin|end) (\S+)$", tex, re.M)
    require(tags == [(edge, key) for key in expected for edge in ("begin", "end")],
            "empty, duplicate or unregistered passage")
    require(tex.count(r"\begin{tabular}") == tex.count(r"\end{tabular}") == 2,
            "unexpected table count")
    actual = {}
    for key in expected:
        left, right = f"% begin {key}\n", f"\n% end {key}"
        actual[key] = tex.split(left)[1].split(right)[0]
        inspect_tex(key, actual[key])
    for key in expected:
        require(actual[key] == expected[key], f"TeX {key} differs from source table")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="keep results in a new directory outside this tree")
    args = parser.parse_args()
    hashes, files = inventory()
    tex = files["paper.tex"].read_text()
    claims = load_json(files["claims.json"])
    by_id = unique((row["id"], row) for row in claims["claims"])
    require(list(by_id) == list("MPQRSLDCHKG"), "claim keys")
    for key, row in by_id.items():
        label = "sec:" + key
        require(row["locations"] == ["paper.tex#" + label] and
                tex.count(r"\label{" + label + "}") == 1, "claim location " + key)
        require(row["evidence_files"] and set(row["evidence_files"]) <= files.keys(),
                "claim files " + key)
    archived = source_tables(ROOT / "replay")
    check_tex(tex, passages(*archived))
    require(markdown(*archived) == files["TABLES.md"].read_text(), "TABLES.md differs")
    for name, path in files.items():
        require(digest(path) == hashes[name], "digest mismatch " + name)
    print(f"Manifest OK ({len(files)} files), 11 claim references OK", flush=True)
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        output = args.output.resolve() if args.output else work / "results"
        require(not output.is_relative_to(ROOT) and not output.exists(), "need a new external output")
        mode = "-OB" if sys.flags.optimize else "-B"
        env = dict(os.environ, PYTHONOPTIMIZE=str(sys.flags.optimize), PYTHONDONTWRITEBYTECODE="1")
        subprocess.run([sys.executable, mode, "replay/run.py", output], cwd=ROOT, check=True, env=env)
        measured = source_tables(output)
        require(measured == archived, "source table projection differs")
        for group in ("legacy", "rank"):
            rel = group + "/TABLES.md"
            require((output / rel).read_bytes() == files["replay/" + rel].read_bytes(),
                    "replay mismatch " + group)
        expected = passages(*measured)
        check_tex(tex, expected)
        require(markdown(*measured) == files["TABLES.md"].read_text(), "measured cells differ")
        layout = work / "layout.txt"
        subprocess.run(["pdftotext", "-layout", "paper.pdf", layout], cwd=ROOT, check=True)
        layout_check(layout, expected)
    require(inventory() == (hashes, files) and
            all(digest(path) == hashes[name] for name, path in files.items()), "distribution changed")
    print("PASS P 25/25, orders 30/30, denominators 6/6")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, IndexError, TypeError, subprocess.SubprocessError) as error:
        sys.exit(f"FAIL {error}")

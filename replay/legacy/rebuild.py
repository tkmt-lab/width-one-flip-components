"""Recompute seven finite tables with the fixed models, coordinates and wire samples."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
MODEL = HERE / "model"
CLI = MODEL / "cli.py"
PYTHON = [sys.executable, "-OB" if sys.flags.optimize else "-B"]
SHAPES = tuple(product((2, 3), repeat=2))
RANK = HERE.parent / "rank"
sys.path[:0] = [str(MODEL), str(RANK / "index")]
import cases
from count import count
from geometry import generate
from neighbors import canonical_faces, neighbors, read_word


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate JSON key")
    return result


def load(name):
    return json.loads((HERE / "data" / name).read_bytes(), object_pairs_hook=unique)


def command(args, payload=None):
    return subprocess.run(args, input=payload, stdout=subprocess.PIPE, check=True).stdout


def day_examples():
    day = command([*PYTHON, MODEL / "day_one.py"])
    result = []
    for row in json.loads(day)["cases"]:
        sizes = sorted(map(len, row["components"]))
        result.append([f"{row['m']} × {row['n']}", str(tuple(row["b"])), str(tuple(row["a"])),
                       row["triangulations"], row["unrestricted_edges"], len(row["vertices"]),
                       len(row["edges"]), len(sizes), ", ".join(map(str, sizes))])
    return result


def p_table(tmp):
    engine = tmp / "sweep"
    subprocess.run(["g++", "-std=c++17", "-O2", MODEL / "sweep.cpp", "-o", engine], check=True)
    table = []
    for m, n in SHAPES:
        graph = generate(m, n)
        words = sorted(graph)
        limit = n ** (m + 1) * m ** (n + 1)
        lines = [f"{m} {n} 0 {limit} {len(words)}"]
        for word in words:
            bottom, top, adjacent = graph[word]
            indices = [words.index(other) for other in sorted(adjacent)]
            fields = [word, *bottom, *top, len(indices), *indices]
            lines.append(" ".join(map(str, fields)))
        rows = command([engine], ("\n".join(lines) + "\n").encode()).splitlines()
        require(len(rows) == limit and len(words) == comb(m + n, m), "incomplete P graph or rows")
        totals = [0] * 4
        for i, line in enumerate(rows):
            rank, members, pairs, reachable, reach_errors, dist_errors = map(int, line.split())
            require(rank == i and 0 <= members <= len(words) and pairs == members**2
                    and 0 <= reachable <= pairs and 0 <= reach_errors <= pairs
                    and 0 <= dist_errors <= reachable, "invalid capacity row")
            for j, v in enumerate([pairs, reachable, reach_errors, dist_errors]):
                totals[j] += v
        table.append([f"{m} × {n}", limit, *totals])
    return total(table, "合計")


def total(rows, label):
    require(bool(rows), "empty table")
    columns = zip(*(row[1:] for row in rows), strict=True)
    return [*rows, [label, *map(sum, columns)]]


def group_keys(m, n):
    for caps in product((1, 2), repeat=m + n + 2):
        bottom, top = caps[:m + 1], caps[m + 1:]
        bs = [f"B{i}" for i in range(1, m) if bottom[i] == 1]
        ts = [f"T{i}" for i in range(1, n) if top[i] == 1]
        size = len(bs) + len(ts)
        for slots in combinations(range(size), len(bs)):
            b, t = iter(bs), iter(ts)
            yield bottom, top, tuple(next(b) if i in slots else next(t) for i in range(size))


def members(catalog, truth, m, n):
    groups = [g for g in truth if (len(g["bottom"]) - 1, len(g["top"]) - 1) == (m, n)]
    expected = set(group_keys(m, n))
    counts = Counter()
    sides = Counter()
    queries, states = [], []
    faces = {r["word"]: r["triangles"] for r in catalog}
    require(all(set(word) == {"B", "T"} and word.count("B") == m and word.count("T") == n
                for word in faces), "invalid coordinate word")
    require(len(faces) == len(catalog) == comb(m + n, m), "duplicate or missing coordinates")
    for group in groups:
        bottom, top, order = (tuple(group[k]) for k in ("bottom", "top", "order"))
        require(all(type(cap) is int and cap in (1, 2) for cap in (*bottom, *top)),
                "capacity outside the finite domain")
        require((bottom, top, order) in expected, "duplicate or unregistered group")
        expected.remove((bottom, top, order))
        rows = group["rows"]
        words = [r[0] for r in rows]
        require(words == sorted(set(words)) and set(words) <= faces.keys(), "invalid member word")
        require(count(bottom, top, order) == len(words), "coordinate count differs")
        counts[len(words)] += 1
        queries.append(json.dumps(dict(bottom=bottom, top=top, order=order), separators=(",", ":")).encode())
        states.append("yes" if rows else "no")
        for i, (word, prev, nxt) in enumerate(rows):
            require((prev, nxt) == (words[i - 1] if i else None, words[i + 1] if i + 1 < len(rows) else None),
                    "missing or misplaced adjacent word")
            observed = neighbors(bottom, top, order, faces[word])
            for side, (wanted, actual) in enumerate(zip((prev, nxt), observed, strict=True)):
                if wanted is None:
                    require(actual is None, "missing boundary")
                    sides["missing", side] += 1
                else:
                    require(canonical_faces(actual) == canonical_faces(faces[wanted]), "wrong neighbor")
                    reverse = neighbors(bottom, top, order, actual)[1 - side]
                    require(canonical_faces(reverse) == canonical_faces(faces[word]), "wrong reverse neighbor")
                    sides["inverse"] += 1
                sides[side] += 1
    require(not expected, "missing coordinate group")
    label = f"{m}×{n}"
    boards = len({(tuple(g["bottom"]), tuple(g["top"])) for g in groups})
    zero, single = counts[0], counts[1]
    positive = len(groups) - zero
    size = sum(k * v for k, v in counts.items())
    return ([label, len(faces), boards, len(groups), zero, positive, positive - single, size],
            [label, boards, len(groups), zero, single, size, sides[0], sides[1],
             sides["missing", 0], sides["missing", 1], sides["inverse"]],
            (f"finite-{m}x{n}", b"\n".join(queries) + b"\n", states))


def splice(raw, faces):
    pos = raw.rfind(b"}")
    require(pos >= 0, "invalid solve request")
    addition = b',"faces":' + json.dumps(faces, separators=(",", ":")).encode()
    return raw[:pos] + addition + raw[pos:]


def physical(data):
    if not data:
        return []
    lines = data.split(b"\n")
    return lines[:-1] if lines[-1] == b"" else lines


def dp(mode, payload):
    return command([*PYTHON, CLI, mode], payload)


def solve_batch(name, payload, statuses, digests):
    fixed_input, fixed_out, check_input, check_out = digests
    require(sha256(payload).hexdigest() == fixed_input, f"{name}: input digest")
    output = dp("solve", payload)
    require(sha256(output).hexdigest() == fixed_out, f"{name}: response digest")
    checks = []
    lines = zip(physical(payload), physical(output), statuses, strict=True)
    for i, (raw, answer, status) in enumerate(lines, 1):
        reply = json.loads(answer, object_pairs_hook=unique)
        require(reply["line"] == i and reply["status"] == status, f"{name}: solve line {i}")
        if status == "yes":
            query = json.loads(raw, parse_int=str, object_pairs_hook=unique)
            # A degree is at most the total number of vertices minus one.
            cap = len(query["bottom"]) + len(query["top"])

            def bounded(digits):
                return cap if len(digits) > len(str(cap)) else min(int(digits), cap)

            read_word([bounded(s) for s in query["bottom"]], [bounded(s) for s in query["top"]],
                      query["order"], reply["faces"])
            checks.append(splice(raw, reply["faces"]))
    if checks:
        data = b"\n".join(checks) + b"\n"
        require(sha256(data).hexdigest() == check_input, f"{name}: check input digest")
        answers = dp("check", data)
        require(sha256(answers).hexdigest() == check_out, f"{name}: check response digest")
        result = [json.loads(line) for line in physical(answers)]
        require(result == [dict(line=i + 1, status="yes") for i in range(len(checks))], f"{name}: reread")
    else:
        require(check_input is None and check_out is None, f"{name}: missing replies")
    return len(statuses), len(checks)


def long_rows():
    bundle = load("wire-streams.json")
    names = ["long." + n + ".jsonl" for n in ("solve.in", "solve.out", "check.in", "check.out")]
    require(set(bundle) == set(names), "unexpected wire stream inventory")
    require(all(isinstance(bundle[n], str) and bundle[n] for n in names), "invalid wire sample")
    raw, answers, checked, verdicts = [bundle[n].encode("utf-8") for n in names]
    require(dp("solve", raw) == answers and dp("check", checked) == verdicts, "long wire output differs")
    result = []
    streams = zip(raw.splitlines(keepends=True), answers.splitlines(),
                  checked.splitlines(keepends=True), verdicts.splitlines(), strict=True)
    for query, answer, submitted, verdict in streams:
        reply = json.loads(answer)
        faces = reply["faces"]
        require(splice(query, faces) == submitted, "long input bytes differ")
        result.append([len(json.loads(query, parse_int=str)["bottom"][0]), len(faces), reply["status"],
                       json.loads(verdict)["status"], "一致"])
    return result


TABLES = [
    (
        '初日例のフリップグラフ',
        '| $m$ × $n$ | 下列容量 | 上列容量 | 全分割 | 全辺 | 許容分割 | 許容辺 | 連結成分 | 成分サイズ（昇順） |',
        '|---|---|---|---:|---:|---:|---:|---:|---|',
    ),
    (
        'P の有限確認',
        '| $m$ × $n$ | 容量表 | 許容分割の順序対 | 到達対 | 到達性の不一致（対） | 距離の不一致（到達対） |',
        '|---|---:|---:|---:|---:|---:|',
    ),
    (
        'DP 接続',
        '| 底×上 | 容量表 | 指定順 | 可 | 不可 |',
        '| --- | --- | --- | --- | --- |',
    ),
    (
        'DP 返却面',
        '| 入力群 | solve 行 | 返却あり | 適合 | 不適合 | 未検査 | 元行で再受理 |',
        '| --- | --- | --- | --- | --- | --- | --- |',
    ),
    (
        'DP 長容量',
        '| 先頭容量の桁数 | 返却三角形数 | solve | check | 元行の復元 |',
        '| --- | --- | --- | --- | --- |',
    ),
    (
        '計数',
        '| 底長×上長 | 無制約の分割 | 容量表 | 問数 | 零の問 | 正の問 | 複数解の問 | 総分割数（容量表・分割の組） |',
        '|---|---:|---:|---:|---:|---:|---:|---:|',
    ),
    (
        '前後解',
        '| 底×上 | 容量表数 | 指定群数 | 空群数 | 唯一解群数 | 適合分割数 | 前一致 | 次一致 | 前の欠値 | 次の欠値 | 逆照会一致 |',
        '|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|',
    ),
]


def render(tables):
    chunks = []
    for index, ((title, header, rule), data) in enumerate(zip(TABLES, tables, strict=True)):
        require(bool(data), title + ": empty table")
        lines = ["## " + title, "", header, rule]
        for row in data:
            cells = [f"{v:,}" if type(v) is int and index in (1, 5, 6) else str(v) for v in row]
            require(len(cells) == len(header.strip("|").split("|")), title + ": wrong width")
            lines.append("| " + " | ".join(cells) + " |")
        chunks.append("\n".join(lines))
    return ("\n\n".join(chunks) + "\n").encode()


def rebuild(dest):
    require(not dest.exists(), "output already exists")
    truth = load("truth.json")
    catalog = load("catalog.json")
    require(catalog.keys() == {f"{m}x{n}" for m, n in SHAPES}, "unregistered catalog shape")
    require(all((len(g["bottom"]) - 1, len(g["top"]) - 1) in SHAPES for g in truth), "unregistered group shape")
    fixed = load("solve-hashes.json")
    require(bool(fixed), "empty solve fingerprint table")
    for digests in fixed.values():
        require(isinstance(digests, list) and len(digests) == 4 and None not in digests[:2]
                and (digests[2] is None) == (digests[3] is None), "invalid fingerprint row")
        require(all(type(digest) is str and len(digest) == 64
                    and set(digest) <= set("0123456789abcdef")
                    for digest in digests if digest is not None), "invalid SHA-256")
    dp_rows, count_rows, neighbor_rows = [], [], []
    batches = []
    for m, n in SHAPES:
        counts, sides, batch = members(catalog[f"{m}x{n}"], truth, m, n)
        count_rows.append(counts)
        neighbor_rows.append(sides)
        batches.append(batch)
        dp_rows.append([counts[0], counts[2], counts[3], counts[5], counts[4]])
    for name, payload, labels in cases.batches("solve"):
        batches.append((name, payload, [status for _, status in labels]))
    names = [b[0] for b in batches]
    require(len(names) == len(set(names)) and set(names) == fixed.keys(), "unregistered or missing batch")
    samples = []
    for label, group in (("有限域", batches[:len(SHAPES)]), ("追加の固定入力", batches[len(SHAPES):])):
        solves = returned = 0
        for name, payload, states in group:
            lines, accepted = solve_batch(name, payload, states, fixed[name])
            solves += lines
            returned += accepted
        samples.append([label, solves, returned, returned, 0, 0, returned])
    with tempfile.TemporaryDirectory() as tmp:
        data = render([
            day_examples(), p_table(Path(tmp)), total(dp_rows, "計"),
            total(samples, "計"), long_rows(), total(count_rows, "合計"),
            total(neighbor_rows, "計"),
        ])
    require(data == (HERE / "TABLES.md").read_bytes(), "regenerated legacy table cells differ")
    dest.mkdir(parents=True)
    (dest / "TABLES.md").write_bytes(data)
    print(f"{sha256(data).hexdigest()}  TABLES.md (7 tables)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    try:
        rebuild(parser.parse_args().output)
    except (ValueError, KeyError, OSError, TypeError, IndexError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))

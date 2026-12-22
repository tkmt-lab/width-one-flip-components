"""Measure count, neighbor and rank queries against coordinate groups.

Hash the sorted groups in the same format as the supplied JSONL catalog.
Run this file to print the measurements, including zero mismatch counts.
"""

import hashlib
import json
from collections import Counter, defaultdict
from pathlib import Path
from runpy import run_path


RANK = Path(__file__).resolve().parents[1]
TRUTH = RANK / "controls/truth.py"
COUNT = RANK / "index/count.py"
NEIGHBORS = RANK / "index/neighbors.py"
INDEX = RANK / "index/rank_index.py"

METRICS = ("count", "rank", "unrank", "prev", "next", "prev_some", "prev_none",
           "next_some", "next_none", "reverse_prev", "reverse_next")


def truth_bytes(bottom, top, order, items):
    positions = [dict(rank=i, word=word, triangles=faces)
                 for i, (word, faces) in enumerate(items)]
    record = dict(bottom=bottom, top=top, order=order, positions=positions)
    return (json.dumps(record, separators=(",", ":")) + "\n").encode("utf-8")


def matches_faces(answer, expected):
    """Expected geometry is sorted. Sort only presentation, retaining repetitions."""
    if answer is None or expected is None:
        return answer is expected
    if not isinstance(answer, (tuple, list)):
        return False
    normalized = []
    for face in answer:
        if not isinstance(face, (tuple, list)) or len(face) != 3:
            return False
        if any(not isinstance(point, (tuple, list)) or len(point) != 2
               or any(type(x) is not int for x in point) for point in face):
            return False
        normalized.append(tuple(sorted(tuple(point) for point in face)))
    return tuple(sorted(normalized)) == expected


def record(stats, name, matched):
    stats[name] += 1
    stats[name + "_bad"] += int(not matched)


def run():
    groups = run_path(str(TRUTH))["groups"]
    count = run_path(str(COUNT))["count"]
    neighbors = run_path(str(NEIGHBORS))["neighbors"]
    index = run_path(str(INDEX))
    rank, unrank = index["rank"], index["unrank"]
    stats_by_shape = defaultdict(Counter)
    capacities = defaultdict(set)
    digest = hashlib.sha256()
    size = 0

    for bottom, top, order, items in groups():
        query = (bottom, top, order)
        shape = f"{len(bottom) - 1}x{len(top) - 1}"
        stats = stats_by_shape[shape]
        capacities[shape].add((bottom, top))
        row = truth_bytes(*query, items)
        digest.update(row)
        size += len(row)

        length = len(items)
        stats["groups"] += 1
        stats["empty"] += int(length == 0)
        stats["unique"] += int(length == 1)
        stats["multiple"] += int(length >= 2)
        stats["partitions"] += length
        stats["valid_ranks"] += length
        observed = count(*query)
        record(stats, "count", type(observed) is int and observed == length)

        for i, (_, faces) in enumerate(items):
            position = rank(*query, faces)
            record(stats, "rank", type(position) is int and position == i)
            record(stats, "unrank", matches_faces(unrank(*query, i), faces))

            previous, following = neighbors(*query, faces)
            for name, actual, j, return_side in (
                ("prev", previous, i - 1, 1),
                ("next", following, i + 1, 0),
            ):
                expected = items[j][1] if 0 <= j < length else None
                matched = matches_faces(actual, expected)
                record(stats, name, matched)
                record(stats, name + ("_none" if expected is None else "_some"), matched)
                if actual is not None:
                    back = neighbors(*query, actual)[return_side]
                    record(stats, "reverse_" + name, matches_faces(back, faces))

    for shape, stats in stats_by_shape.items():
        stats["tables"] = len(capacities[shape])
        for metric in METRICS:
            stats.setdefault(metric, 0)
            stats.setdefault(metric + "_bad", 0)
    return {"shapes": dict(stats_by_shape),
            "truth_sha256": digest.hexdigest(), "truth_bytes": size}


if __name__ == "__main__":
    result = run()
    print(json.dumps(result, indent=2, sort_keys=True))
    failures = sum(stats[metric + "_bad"] for stats in result["shapes"].values()
                   for metric in METRICS)
    raise SystemExit(int(failures != 0))

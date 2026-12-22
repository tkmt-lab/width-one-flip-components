"""Compare an index module against the complete small coordinate catalog (JSONL)."""

import argparse
from collections import Counter, defaultdict
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import sys

from truth import catalog_faces, groups


def emit(record):
    print(json.dumps(record, ensure_ascii=False, separators=(",", ":"), default=repr))


def load_index(path):
    path = path.resolve(strict=True)
    spec = spec_from_file_location("_strip_candidate", path)
    module = module_from_spec(spec)
    sys.modules[spec.name] = module
    sys.path.insert(0, str(path.parent))
    spec.loader.exec_module(module)
    if not all(callable(getattr(module, name, None)) for name in ("rank", "unrank")):
        raise ValueError("index module needs callable rank and unrank")
    return module


def canonical(triangles):
    """Return a sorted multiset. Check types before Python can equate True and 1."""
    if not isinstance(triangles, (list, tuple)):
        raise ValueError("expected a triangle array")
    result = []
    for face in triangles:
        if not isinstance(face, (list, tuple)) or len(face) != 3:
            raise ValueError("expected a face with three vertices")
        points = []
        for point in face:
            if (not isinstance(point, (list, tuple)) or len(point) != 2
                    or any(type(v) is not int for v in point)):
                raise ValueError("expected an integer coordinate pair")
            points.append(tuple(point))
        result.append(tuple(sorted(points)))
    return tuple(sorted(result))


def displayed(faces, reverse):
    if reverse:
        return [[list(p) for p in reversed(face)] for face in reversed(faces)]
    return [[list(p) for p in face] for face in faces]


def compare_group(index, bottom, top, order, items, stats):
    def check(kind, position, faces, expected, word=None):
        stats[kind] += 1
        query = (list(bottom), list(top), list(order))
        rank_call = kind.startswith("rank")
        reverse = kind == "rank_reordered"
        exception = expected if isinstance(expected, type) else None
        try:
            if rank_call:
                actual = index.rank(*query, displayed(faces, reverse))
            else:
                actual = index.unrank(*query, position)
        except Exception as exc:
            if exception and isinstance(exc, exception):
                return
            actual = {"exception": type(exc).__name__, "message": str(exc)}
        else:
            if exception is None:
                if rank_call:
                    if type(actual) is int and actual == expected:
                        return
                else:
                    try:
                        if canonical(actual) == expected:
                            return
                    except ValueError:
                        pass

        stats["mismatches"] += 1
        emit(dict(event="mismatch", check=kind, bottom=bottom, top=top, order=order,
                  position=position, word=word,
                  triangles=displayed(faces, reverse) if rank_call else faces,
                  expected={"exception": exception.__name__} if exception else expected,
                  actual=actual))

    stats["orders"] += 1
    stats["empty"] += int(len(items) == 0)
    stats["singleton"] += int(len(items) == 1)
    for i, (word, faces) in enumerate(items):
        check("rank", i, faces, i, word)
        check("unrank", i, faces, faces, word)
        check("rank_reordered", i, faces, i, word)
    for i in (-1, len(items)):
        check("unrank_bounds", i, None, IndexError)

    accepted = {faces for _, faces in items}
    for faces in catalog_faces(len(bottom) - 1, len(top) - 1):
        if faces not in accepted:
            check("rank_incompatible", None, faces, ValueError)
    if items:
        word, faces = items[0]
        for damaged in (faces[1:], faces + faces[:1], faces[:1] + faces[:-1]):
            check("rank_malformed", None, damaged, ValueError, word)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index", type=Path)
    args = parser.parse_args()
    index = load_index(args.index)
    by_shape = defaultdict(Counter)
    tables = set()
    for bottom, top, order, items in groups():
        shape = len(bottom) - 1, len(top) - 1
        stats = by_shape[shape]
        if (bottom, top) not in tables:
            tables.add((bottom, top))
            stats["tables"] += 1
        compare_group(index, bottom, top, order, items, stats)

    total = Counter()
    for shape, stats in sorted(by_shape.items()):
        stats.setdefault("mismatches", 0)
        total.update(stats)
        emit(dict(event="board", shape=shape, **stats))
    # The saved totals are cross-checks after truth generation.
    counts = tuple(total[key] for key in ("tables", "orders", "rank", "unrank"))
    coverage = counts == (576, 992, 2656, 2656)
    emit(dict(event="total", coverage_ok=coverage, **total))
    return int(not coverage or bool(total["mismatches"]))


if __name__ == "__main__":
    sys.exit(main())

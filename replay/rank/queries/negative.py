"""Measure rejection contracts against coordinate truth, including empty groups."""

from itertools import groupby
from pathlib import Path
from runpy import run_path


RANK_RUN = Path(__file__).resolve().parents[1]
RANK_CASES = ("minus_one", "upper_empty", "upper_nonempty")
FACE_CASES = ("other_order", "over_capacity", "outside_board", "missing_face",
              "duplicate_extra", "duplicate_replaced")


def empty_counts():
    return {
        case: {entry: {"attempted": 0, "rejected": 0} for entry in entries}
        for cases, entries in ((RANK_CASES, ("unrank",)), (FACE_CASES, ("rank", "neighbors")))
        for case in cases
    }


def damaged_examples(faces, m, n):
    # A rigid translation keeps the incidences but puts every vertex off the board.
    offset = max(m, n) + 1
    translated = tuple(tuple((x + offset, y) for x, y in face) for face in faces)
    yield "outside_board", translated
    yield "missing_face", faces[1:]
    yield "duplicate_extra", faces + faces[:1]
    # Keep the total number of triangles unchanged while doubling the first.
    yield "duplicate_replaced", faces[:1] + faces[:-1]


def run():
    truth = run_path(str(RANK_RUN / "controls/truth.py"))
    index = run_path(str(RANK_RUN / "index/rank_index.py"))
    neighbors = run_path(str(RANK_RUN / "index/neighbors.py"))
    face_entries = (index["rank"], neighbors["neighbors"])
    by_shape = {}
    failures = []

    def check(counts, case, function, query, argument, expected):
        tally = counts[case][function.__name__]
        tally["attempted"] += 1
        try:
            result = function(*query, argument)
        except expected:
            tally["rejected"] += 1
            return
        except Exception as exc:
            actual = {"exception": type(exc).__name__, "message": str(exc)}
        else:
            actual = {"returned": result}
        bottom, top, order = query
        failures.append({"case": case, "entry": function.__name__, "bottom": bottom,
                         "top": top, "order": order, "argument": argument,
                         "expected_exception": expected.__name__, "actual": actual})

    for (bottom, top), table in groupby(truth["groups"](), key=lambda group: group[:2]):
        m, n = len(bottom) - 1, len(top) - 1
        shape = f"{m}x{n}"
        if shape not in by_shape:
            by_shape[shape] = empty_counts()
        counts = by_shape[shape]
        catalog = truth["catalog_faces"](m, n)
        groups = [(order, items) for _, _, order, items in table]
        allowed = {faces for _, items in groups for _, faces in items}

        for order, items in groups:
            query = (bottom, top, order)
            upper_case = "upper_nonempty" if items else "upper_empty"
            check(counts, "minus_one", index["unrank"], query, -1, IndexError)
            check(counts, upper_case, index["unrank"], query, len(items), IndexError)

            members = {faces for _, faces in items}
            for faces in catalog:
                if faces in members:
                    continue
                case = "other_order" if faces in allowed else "over_capacity"
                for function in face_entries:
                    check(counts, case, function, query, faces, ValueError)

            # On an empty group no valid seed exists; keep the query and take a
            # geometrically valid unrestricted seed. No input is pre-normalized.
            seed = items[0][1] if items else catalog[0]
            for case, faces in damaged_examples(seed, m, n):
                for function in face_entries:
                    check(counts, case, function, query, faces, ValueError)

    return {"by_shape": by_shape, "failures": failures}

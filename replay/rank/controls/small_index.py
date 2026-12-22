"""Test double for the four small boards, built by choosing bottom-step slots."""

from functools import lru_cache
from itertools import combinations


def _canonical(triangles):
    """Ignore storage order while preserving every coordinate and multiplicity."""
    if not isinstance(triangles, (list, tuple)):
        raise ValueError("expected a sequence of faces")
    result = []
    for face in triangles:
        if not isinstance(face, (list, tuple)) or len(face) != 3:
            raise ValueError("expected a triangle")
        points = []
        for point in face:
            if (not isinstance(point, (list, tuple)) or len(point) != 2
                    or any(type(coord) is not int for coord in point)):
                raise ValueError("expected a pair of integer coordinates")
            points.append(tuple(point))
        result.append(tuple(sorted(points)))
    return tuple(sorted(result))


def _walk(bottom, top, bottom_slots):
    """Return the encountered marks and faces, or None if a capacity is exceeded."""
    m, n = len(bottom) - 1, len(top) - 1
    i = j = 0
    bottom_use = [0] * len(bottom)
    top_use = [0] * len(top)
    marks, faces = [], []
    for slot in range(m + n):
        current_bottom, current_top = (i, 0), (j, 1)
        if slot in bottom_slots:
            top_use[j] += 1
            if top_use[j] > top[j]:
                return None
            i += 1
            arrival = (i, 0)
            if i < m and bottom[i] == 1:
                marks.append(f"B{i}")
        else:
            bottom_use[i] += 1
            if bottom_use[i] > bottom[i]:
                return None
            j += 1
            arrival = (j, 1)
            if j < n and top[j] == 1:
                marks.append(f"T{j}")
        faces.append((current_bottom, current_top, arrival))
    return tuple(marks), _canonical(faces)


@lru_cache(maxsize=16)
def _group(bottom, top, order):
    m, n = len(bottom) - 1, len(top) - 1
    if m not in (2, 3) or n not in (2, 3):
        raise ValueError("this control covers row lengths 2 and 3")
    result = []
    # At the first different slot, the earlier combination places B there.
    for bottom_slots in combinations(range(m + n), m):
        record = _walk(bottom, top, bottom_slots)
        if record is not None and record[0] == order:
            result.append(record[1])
    return tuple(result)


def rank(bottom, top, order, triangles):
    faces = _canonical(triangles)
    return _group(tuple(bottom), tuple(top), tuple(order)).index(faces)


def unrank(bottom, top, order, r):
    group = _group(tuple(bottom), tuple(top), tuple(order))
    if not 0 <= r < len(group):
        raise IndexError(r)
    # Return a different storage order to exercise the coordinate comparison.
    return [[list(point) for point in reversed(face)] for face in reversed(group[r])]

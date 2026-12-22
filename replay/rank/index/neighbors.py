"""Lexicographic neighbors of a triangulation of two lattice rows."""

from collections.abc import Sequence
from itertools import groupby


def canonical_faces(triangles):
    """Sort points and then faces without discarding multiplicities."""
    if not isinstance(triangles, Sequence):
        raise ValueError("expected a sequence of triangles")
    faces = []
    for triangle in triangles:
        if not isinstance(triangle, Sequence) or len(triangle) != 3:
            raise ValueError("a face must have three vertices")
        points = []
        for point in triangle:
            if (not isinstance(point, Sequence) or isinstance(point, (bytes, bytearray))
                    or len(point) != 2
                    or any(type(coordinate) is not int for coordinate in point)):
                raise ValueError("each vertex must be a pair of integers")
            points.append(tuple(point))
        faces.append(tuple(sorted(points)))
    return tuple(sorted(faces))


def faces_for_word(word):
    """Place each face on the right of the current edge B_i T_j."""
    i = j = 0
    faces = []
    for letter in word:
        if letter == "B":
            faces.append([[i, 0], [i + 1, 0], [j, 1]])
            i += 1
        elif letter == "T":
            faces.append([[i, 0], [j, 1], [j + 1, 1]])
            j += 1
        else:
            raise ValueError("unknown step")
    return faces


def read_word(bottom, top, order, triangles):
    """Read coordinate faces under a validated capacity and order specification."""
    m, n = len(bottom) - 1, len(top) - 1
    if not isinstance(triangles, Sequence) or len(triangles) != m + n:
        raise ValueError("expected m+n faces")
    faces = canonical_faces(triangles)
    transitions = []
    edges = []
    for face_index, face in enumerate(faces):
        if face_index and faces[face_index - 1] == face:
            raise ValueError("duplicate triangle")
        rows = [[], []]
        for x, y in face:
            if y not in (0, 1) or not 0 <= x <= (m, n)[y]:
                raise ValueError("vertex outside the two rows")
            rows[y].append(x)
        if not rows[0] or not rows[1]:
            raise ValueError("triangle lies on one row")
        base_row = 0 if len(rows[0]) == 2 else 1
        left, right = rows[base_row]  # coordinates already sorted in each row
        if left + 1 != right:
            raise ValueError("expected a horizontal unit edge")
        transitions.append((rows[0][0], rows[1][0], "BT"[base_row]))
        a, b, c = face  # a <= b <= c gives canonical undirected edges
        edges.extend(((a, b), (a, c), (b, c)))

    # Each step strictly increases (i,j) in tuple order. Sorting left edges
    # puts a valid chain in traversal order even when the input was shuffled.
    i = j = 0
    steps = []
    arrivals = []
    for left_i, left_j, letter in sorted(transitions):
        if (left_i, left_j) != (i, j):
            raise ValueError("broken face chain from the left leg")
        steps.append(letter)
        if letter == "B":
            i += 1
            if i < m and bottom[i] == 1:
                arrivals.append(f"B{i}")
        else:
            j += 1
            if j < n and top[j] == 1:
                arrivals.append(f"T{j}")
    if (i, j) != (m, n):
        raise ValueError("face chain does not reach the right leg")
    if arrivals != list(order):
        raise ValueError("specified arrival order differs")
    word = "".join(steps)
    if canonical_faces(faces_for_word(word)) != faces:
        raise ValueError("the faces do not meet along the prescribed cross-edges")

    degree = [[0] * (m + 1), [0] * (n + 1)]
    for ((x1, y1), (x2, y2)), _ in groupby(sorted(edges)):
        degree[y1][x1] += 1
        degree[y2][x2] += 1
    for counts, capacities in zip(degree, (bottom, top)):
        for x, (observed, capacity) in enumerate(zip(counts, capacities)):
            if not observed:
                raise ValueError("unused lattice point")
            base_degree = 2 if x in (0, len(counts) - 1) else 3
            if observed - base_degree > capacity:
                raise ValueError("vertex degree exceeds its bound")

    return word


def _arrived_counts(ranks):
    counts = []
    arrived = 0
    for rank in ranks:
        arrived += rank is not None
        counts.append(arrived)
    return counts


def _suffix_runs(bottom, top, bottom_rank, top_rank, stats):
    """Least feasible initial run, by position and first letter; 0 means absent."""
    m, n = len(bottom) - 1, len(top) - 1
    bottom_arrived = _arrived_counts(bottom_rank)
    top_arrived = _arrived_counts(top_rank)
    starts_b = [[0] * (n + 1) for _ in range(m + 1)]
    starts_t = [[0] * (n + 1) for _ in range(m + 1)]
    for i in range(m, -1, -1):
        for j in range(n, -1, -1):
            consumed = bottom_arrived[i] + top_arrived[j]
            if i < m and bottom_rank[i + 1] in (None, consumed):
                # Stop the run after one B if a T or the empty suffix follows.
                if (i + 1 == m and j == n) or starts_t[i + 1][j]:
                    starts_b[i][j] = 1
                else:
                    child_run = starts_b[i + 1][j]
                    if 0 < child_run < top[j]:
                        starts_b[i][j] = 1 + child_run
            if j < n and top_rank[j + 1] in (None, consumed):
                if (i == m and j + 1 == n) or starts_b[i][j + 1]:
                    starts_t[i][j] = 1
                else:
                    child_run = starts_t[i][j + 1]
                    if 0 < child_run < bottom[i]:
                        starts_t[i][j] = 1 + child_run

    if stats is not None:
        stats["dp_states"] = 2 * (m + 1) * (n + 1)
        stats["dp_edges"] = m * (n + 1) + (m + 1) * n
        stats["dp_nonempty_states"] = sum(
            run > 0 for table in (starts_b, starts_t) for row in table for run in row
        )
    return starts_b, starts_t


def _extend_prefix(state, letter):
    i, j, last, run = state
    return (i + (letter == "B"), j + (letter == "T"), letter,
            1 + run if letter == last else 1)


def word_neighbors(bottom, top, bottom_rank, top_rank, word, stats=None):
    """Find both adjacent words for a checked input. Ranks are zero-based or None."""
    starts_b, starts_t = _suffix_runs(bottom, top, bottom_rank, top_rank, stats)

    def can_start(state, letter):
        i, j, last, run = state
        if letter == "B":
            required, capacity = starts_b[i][j], top[j]
        else:
            required, capacity = starts_t[i][j], bottom[i]
        spent = run if letter == last else 0
        return required > 0 and spent + required <= capacity

    prefixes = [(0, 0, "", 0)]
    for letter in word:
        prefixes.append(_extend_prefix(prefixes[-1], letter))

    def adjacent(replacement, preferred, direction):
        pivot_tests = suffix_tests = 0
        result = None
        for pivot in range(len(word) - 1, -1, -1):
            if word[pivot] == replacement:
                continue
            pivot_tests += 1
            state = prefixes[pivot]
            if not can_start(state, replacement):
                continue
            letters = list(word[:pivot])
            letters.append(replacement)
            state = _extend_prefix(state, replacement)
            while len(letters) < len(word):
                suffix_tests += 1
                # This prefix is completable. If preferred fails, its other child works.
                letter = preferred if can_start(state, preferred) else replacement
                letters.append(letter)
                state = _extend_prefix(state, letter)
            result = "".join(letters)
            break
        if stats is not None:
            stats[direction + "_pivot_tests"] = pivot_tests
            stats[direction + "_suffix_tests"] = suffix_tests
        return result

    return adjacent("B", "T", "prev"), adjacent("T", "B", "next")


def _query(bottom, top, order):
    for row in (bottom, top):
        if not isinstance(row, (list, tuple)) or len(row) < 2:
            raise ValueError("each capacity row needs both endpoints")
        if any(type(c) is not int or c < 1 for c in row):
            raise ValueError("capacities must be positive integers")
    if not isinstance(order, (list, tuple)):
        raise ValueError("order must be a sequence of labels")

    def marked_positions(row):
        return (i for i in range(1, len(row) - 1) if row[i] == 1)

    marked = [marked_positions(bottom), marked_positions(top)]
    rank_rows = [[None] * len(bottom), [None] * len(top)]
    for rank, label in enumerate(order):
        if type(label) is not str or not label or label[0] not in ("B", "T"):
            raise ValueError("expected a B or T arrival label")
        row = 0 if label[0] == "B" else 1
        i = next(marked[row], None)
        if i is None or label != f"{label[0]}{i}":
            raise ValueError("unexpected, repeated or out-of-order label")
        rank_rows[row][i] = rank
    if any(next(positions, None) is not None for positions in marked):
        raise ValueError("order omits a marked arrival")
    return rank_rows


def _neighbors(bottom, top, order, triangles, stats=None):
    bottom_rank, top_rank = _query(bottom, top, order)
    word = read_word(bottom, top, order, triangles)
    # Determine the labels above before clipping a capacity on a one-step strip.
    b_cap = [min(c, len(top) - 1) for c in bottom]
    t_cap = [min(c, len(bottom) - 1) for c in top]
    previous, following = word_neighbors(b_cap, t_cap, bottom_rank, top_rank, word, stats)

    def checked_faces(candidate):
        if candidate is None:
            return None
        faces = faces_for_word(candidate)
        if read_word(bottom, top, order, faces) != candidate:
            raise RuntimeError("constructed faces reconstruct a different walk")
        return faces

    return checked_faces(previous), checked_faces(following)


def neighbors(bottom, top, order, triangles):
    """Return (predecessor, successor) as coordinate faces, using None at each end.

    Inputs are lists or tuples. Capacities include the four endpoints. Invalid
    capacity rows, orders, and triangulations raise ValueError.
    """
    return _neighbors(bottom, top, order, triangles)

"""Exact indices of width-one strip triangulations in a fixed arrival group."""

from pathlib import Path
from runpy import run_path


# Mark interior vertices before clipping capacities.
_counter = run_path(str(Path(__file__).with_name("count.py")))
_is_array = _counter["_is_array"]
_row_events = _counter["_row_events"]


def _array_of_length(value, length):
    return _is_array(value) and len(value) == length


def _walk(m, n, triangles):
    """Read the unique chain of faces from the left edge to the right edge."""
    if not _array_of_length(triangles, m + n):
        raise ValueError("a triangulation needs m+n faces")

    # Each horizontal unit edge has exactly one opposite vertex (its apex).
    opposite = ([-1] * m, [-1] * n)
    for vertices in triangles:
        if not _array_of_length(vertices, 3):
            raise ValueError("a triangle needs three vertices")
        rows = ([], [])
        for point in vertices:
            if not _array_of_length(point, 2):
                raise ValueError("a vertex needs two coordinates")
            x, y = point
            if type(y) is not int or y not in (0, 1) or type(x) is not int:
                raise ValueError("expected integer coordinates on the two rows")
            if not 0 <= x <= len(opposite[y]):
                raise ValueError("vertex outside the strip")
            rows[y].append(x)

        if len(rows[0]) not in (1, 2):
            raise ValueError("a face needs vertices on both rows")
        side = 0 if len(rows[0]) == 2 else 1
        left, right = sorted(rows[side])
        if right != left + 1:
            raise ValueError("horizontal edge must be a unit interval")
        if opposite[side][left] != -1:
            raise ValueError("horizontal edge belongs to multiple faces")
        opposite[side][left] = rows[1 - side][0]

    i = j = 0
    while i < m or j < n:
        bottom = i < m and opposite[0][i] == j
        top = j < n and opposite[1][j] == i
        if bottom == top:
            raise ValueError("faces do not form a chain between the end edges")
        if bottom:
            yield "B"
            i += 1
        else:
            yield "T"
            j += 1


class RankIndex:
    """Precompute once for repeated rank and unrank queries in one group."""

    def __init__(self, bottom, top, order):
        if not _is_array(order) or any(
            type(label) is not str or not label.startswith(("B", "T")) for label in order
        ):
            raise ValueError("order must be an array of B/T labels")
        brank, bprefix = _row_events(bottom, "B", order)
        trank, tprefix = _row_events(top, "T", order)
        m, n = len(bottom) - 1, len(top) - 1
        self.m, self.n = m, n
        self.bcap = [min(c, n) for c in bottom]
        self.tcap = [min(c, m) for c in top]

        # Farthest endpoint before an order violation along each straight run.
        self.b_end = [[0] * (n + 1) for _ in range(m + 1)]
        self.t_end = [[0] * (n + 1) for _ in range(m + 1)]
        # B-first counts summed along j, and T-first counts summed along i.
        self.tails_b = [[0] * (n + 2) for _ in range(m + 1)]
        self.tails_t = [[0] * (n + 1) for _ in range(m + 2)]
        for i in range(m, -1, -1):
            for j in range(n, -1, -1):
                next_event = bprefix[i] + tprefix[j] + 1
                self.b_end[i][j] = i
                self.t_end[i][j] = j
                if i < m and brank[i + 1] in (0, next_event):
                    self.b_end[i][j] = self.b_end[i + 1][j]
                if j < n and trank[j + 1] in (0, next_event):
                    self.t_end[i][j] = self.t_end[i][j + 1]

                if (i, j) == (m, n):
                    # Either last run can end here with exactly one empty suffix.
                    self.tails_b[i][j] = self.tails_t[i][j] = 1
                else:
                    self.tails_b[i][j] = self.tails_b[i][j + 1] + self._b_count(i, j, 0)
                    self.tails_t[i][j] = self.tails_t[i + 1][j] + self._t_count(i, j, 0)
        self.total = self._b_count(0, 0, 0) + self._t_count(0, 0, 0)

    def _b_count(self, i, j, used):
        """Completions starting with at least one more B at the current top."""
        end = min(self.b_end[i][j], i + self.tcap[j] - used)
        return self.tails_t[i + 1][j] - self.tails_t[end + 1][j]

    def _t_count(self, i, j, used):
        end = min(self.t_end[i][j], j + self.bcap[i] - used)
        return self.tails_b[i][j + 1] - self.tails_b[i][end + 1]

    def rank(self, triangles):
        """Read an unordered coordinate face array and return its zero-based rank."""
        i = j = b_used = t_used = result = 0
        for step in _walk(self.m, self.n, triangles):
            b_count = self._b_count(i, j, b_used)
            if step == "B":
                if not b_count:
                    raise ValueError("no completion through the supplied B step")
                i += 1
                b_used += 1
                t_used = 0
            else:
                if not self._t_count(i, j, t_used):
                    raise ValueError("no completion through the supplied T step")
                result += b_count
                j += 1
                t_used += 1
                b_used = 0
        return result

    def unrank(self, r):
        """Return the complete coordinate face array at zero-based rank r."""
        if type(r) is not int:
            raise TypeError("rank must be an integer")
        if r < 0 or r >= self.total:
            raise IndexError("rank outside this arrival group")
        i = j = b_used = 0
        triangles = []
        while (i, j) != (self.m, self.n):
            b_count = self._b_count(i, j, b_used)
            if r < b_count:
                triangles.append([[i, 0], [i + 1, 0], [j, 1]])
                i += 1
                b_used += 1
            else:
                triangles.append([[i, 0], [j, 1], [j + 1, 1]])
                r -= b_count
                j += 1
                b_used = 0
        return triangles


def rank(bottom, top, order, triangles):
    """Return a coordinate triangulation's index. Invalid faces raise ValueError."""
    return RankIndex(bottom, top, order).rank(triangles)


def unrank(bottom, top, order, r):
    """Return the coordinate triangulation at r. Out-of-range integers raise IndexError."""
    return RankIndex(bottom, top, order).unrank(r)

"""Count labelled width-one strip triangulations with a given arrival order."""

from collections import deque
from collections.abc import Sequence
from itertools import accumulate


def _is_array(value):
    return isinstance(value, Sequence) and not isinstance(value, (str, bytes, bytearray))


def _row_events(row, prefix, order):
    """Assign one-based global ranks to the designated interiors of one row."""
    if not _is_array(row) or len(row) < 2:
        raise ValueError("each capacity row must have at least two entries")
    if any(type(value) is not int or value < 1 for value in row):
        raise ValueError("capacities must be positive integers")

    events = ((k, label) for k, label in enumerate(order, 1)
              if label.startswith(prefix))
    ranks = [0] * len(row)
    for i in range(1, len(row) - 1):
        if row[i] == 1:
            k, label = next(events, (0, None))
            if label != f"{prefix}{i}":
                raise ValueError("order must contain each designated interior in row order")
            ranks[i] = k
    if next(events, None) is not None:
        raise ValueError("unexpected event in order")
    return ranks, list(accumulate(rank != 0 for rank in ranks))


class _Runs:
    """Weights by terminal run length, shortest first, plus their sum."""

    def __init__(self):
        self.weights = deque()
        self.total = 0

    def advance(self, turns, capacity, allowed):
        if not allowed:
            self.weights.clear()
            self.total = 0
            return
        if len(self.weights) == capacity:
            self.total -= self.weights.pop()
        # Existing entries shift from length r to r+1 without copying them.
        self.weights.appendleft(turns)
        self.total += turns


def count(bottom, top, order):
    """Return the exact number of coordinate face sets for this arrival order.

    Rows are sequences of positive built-in ints, including both ends.
    Order is a sequence of canonical B/T labels for the capacity-one
    interiors, ascending within each row. Invalid inputs raise ValueError.
    Text and byte strings are excluded as containers. A valid order may
    have count zero. Inputs are left intact.
    """
    if not _is_array(order) or any(
        type(label) is not str or not label.startswith(("B", "T")) for label in order
    ):
        raise ValueError("order must be an array of B/T labels")
    brank, bprefix = _row_events(bottom, "B", order)
    trank, tprefix = _row_events(top, "T", order)
    m, n = len(bottom) - 1, len(top) - 1
    bcap = [min(c, n) for c in bottom]
    tcap = [min(c, m) for c in top]

    # At column j keep the B histogram and the T total from the previous row.
    b_runs = [_Runs() for _ in top]
    t_totals = [0] * (n + 1)
    for i in range(m + 1):
        t_runs = _Runs()
        for j in range(n + 1):
            consumed = bprefix[i] + tprefix[j]
            if i:
                turns = t_totals[j] + int((i, j) == (1, 0))
                b_runs[j].advance(turns, tcap[j], brank[i] in (0, consumed))
            if j:
                turns = b_runs[j - 1].total + int((i, j) == (0, 1))
                t_runs.advance(turns, bcap[i], trank[j] in (0, consumed))
            t_totals[j] = t_runs.total
    return b_runs[n].total + t_totals[n]

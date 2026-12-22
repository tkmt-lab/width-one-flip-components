# Comparison tables in Lean

On 2026-12-22 all eight modules passed type checking with the official
release of Lean 4.35.0. For each of the four main declarations listed
below, Lean reported only `propext`, `Classical.choice` and `Quot.sound`.

This release preserves all eight sources and their original namespace.
`R104` is an internal project label.

With the toolchain in `lean-toolchain`
already installed, run `bash formal/verify.sh` from the distribution root.
Check the reported version. The script uses a fresh directory and one
Lean thread. No Mathlib checkout is needed.

In the Lean comments, steps A and B correspond to the paper's B (bottom)
and T (top), respectively. The bottom and top capacity fields are `b` and `a`.

1. Board defines Legal, including endpoint pins. In Encoding,
   **`height_encoding_iff`** assumes positive top length `n` and
   `h(i) ≤ n` for every height. At zero-based cell (i,j), the bit
   means j < h(i), corresponding to T at j+1 before B at i+1.
   For n > 0, `model_decodes` recovers the unique bounded heights.
   The lemma `threshold_oneBit_iff` assumes both sequences are bounded by n.
2. Chains identifies mutual implication along diagonals. Connectivity
   gives the walk criterion. Classification proves **`connected_iff_marked`**
   for two legal tables with positive capacities at every vertex.
3. Extremal counts possible orders. Blocks constructs the boards.
   In Results, **`board_component_bound`** assumes positive capacities
   at every vertex, including the four endpoints, and bounds the number
   of pairwise disconnected legal representatives. For every pair of
   nonnegative mark counts, **`sharp_for_all`** supplies a positive board
   with both lengths at least two and a family attaining the bound and
   covering the legal tables.

A walk here is a proposition of existence. The geometric interpretation,
actual degrees, diagonal exchanges, shortest length and D, C, H, K
are proved in the article. No separate kernel check is claimed.

# What the checks establish

## Proofs and earlier independent checks

The article proves M, Q and R by encoding the geometry, classifying the
chains of implications and constructing a board for each pair of counts.
S identifies the known 2-CNF results and the strip-specific steps.
An independent first analysis followed by comparison with the proofs
and results supported P, Q, R, the reduction in S and the adopted
arguments for D, C, H and K. This included decimal witness recovery,
the counting recurrence, absent neighbors, prefix widths, the two rank
directions and their consistency within one class. The comparison for
G concerns its premise K. The tuple corollary follows on paper.

Those checks predate this English edition. They do not constitute external
peer review, a priority determination or independent type checking.

## Lean type check on 2026-12-22

All [eight modules](formal/README.md) passed type checking with the official
Lean 4.35.0 release on Linux x86-64. The run of `bash formal/verify.sh`
exited with status 0 and no warnings. For each of `height_encoding_iff`,
`connected_iff_marked`, `board_component_bound` and `sharp_for_all`,
Lean reported only `propext`, `Classical.choice` and `Quot.sound`.

The check covers bounded heights and comparison tables, reachability on
tables, the component bound and its attainment. The paper proves the
coordinate correspondence, degrees, flips, shortest distances and D, C, H
and K. The Python checker compares the hashes of the distributed sources,
script and toolchain file with the checked inputs in `PROVENANCE.json`.
It does not invoke Lean.

## Use of AI and responsibility

OpenAI Codex helped derive the component criterion and the construction
attaining the bound. It drafted proofs and the eight Lean modules, wrote
and ran numerical and boundary checks, and prepared the English manuscript
and accompanying files. Codex and Anthropic's Claude reviewed prior work.
Anthropic's Claude Fable helped select results and define the scope.
The records give no model versions for Codex, Fable or the Claude literature
review.
Tatsuhiko Takimoto takes responsibility for the claims and presentation.

## Independent reading of the English manuscript

An AI reader (Claude Opus 5.6) who had no role in preparing the manuscript
first checked the arguments against the claim index and its own small-board
enumerations. It then compared the printed counts and read the Lean statements
without running Lean. It reran the finite checks and used a substitute text
extractor for the PDF. We checked the revised PDF separately with Poppler's
`pdftotext -layout` in both Python modes. This reading was internal.
[The response table](changes.md) lists the editorial changes.

## Two finite ranges

The [table summary](TABLES.md) and both passages of numerical prose in
the paper are projections of two different calculations. For shape
m × n the first uses n^(m+1) m^(n+1) assignments, the second 2^(m+n+2).

* [Seven source tables](replay/legacy/TABLES.md). The first table
  lists three example boards, including the zero-capacity counterexample. For P,
  geometry.py builds the unrestricted coordinate graphs. sweep.cpp
  filters degrees and measures distances by breadth-first search.
  Its bit for a bottom step before a top step complements the paper's
  comparison. Equality and the number of differing bits are unchanged.
  There are 666,660 ordered admissible pairs including self-pairs
  across 7,489 assignments. Reachability disagreements use this entire
  denominator. Distance disagreements use only the 635,386 reachable pairs.
  Both error counts are zero. The remaining tables use fixed coordinates,
  expected group membership and input samples. They include deciding
  992 orders, checking returned witnesses against the original requests,
  long decimal capacities, counts and neighbors. The 114 additional
  requests lie outside the 992-order denominator.
* [Five rank tables](replay/rank/TABLES.md). The replay takes the
  coordinate catalog as given. It runs the actual queries and checks
  their results against the archived measurements. The 576 assignments
  give 992 prescriptions, including 192 empty classes, 288 singletons
  and 512 larger classes. Every one of the 2,656 member inputs supplies
  one valid rank. The two columns are compared separately before combining
  them. Each neighbor direction has 800 missing results and 1,856 present
  ones. The latter yield 3,712 reverse queries in all. Invalid inputs
  and a deliberate transposition of ranks zero and one test the comparison.
  A round trip alone would miss a consistent swap in both maps.

The replay does not regenerate the original coordinate catalogs or prove
the general statements by extrapolation. The tables retain their original
Japanese headings. The checker reads those headers and uses the ordered
shape keys and column units to render the English projection.

## Checking this edition

Run the two commands in [README.md](README.md). The checker validates
the list of files and SHA-256 values, checks the marked TeX passages,
compares the measured tables to the archived ones, and reads the two
tables and numerical sentences from the distributed PDF with pdftotext.
The 25 and 30 cells count five rows each including totals. The two
sentences per range supply three denominators per range. These checks
cover selected passages. They do not interpret arbitrary changes to
mathematical text. Hashes identify bytes relative to the supplied list.
They do not authenticate the publisher.

# Response to the reader for version 1.0.0

Line numbers refer to the revised sources. The reader found no error in the
proofs or numerical results. The statements, proofs, counts, denominators
and exclusions are unchanged.

| Comment | Response | Location |
| --- | --- | --- |
| Major 1 · English guide | Give the version and date. Describe the independent AI reading, its scope and the absence of external peer review. | `README.md:3`, `README.md:110–113` |
| Major 1 · Japanese guide | Give the same date and distinguish the reader's checks from a Lean run and external review. | `README.md:141`, `README.md:176–178` |
| Major 1 · Claim index | Set the release status, clarify the source of the Lean evidence and remove the obsolete review item. Identify the checked inputs and remaining literature gaps. | `claims.json:3`, `claims.json:89`, `claims.json:203–205` |
| Major 1 · Provenance | Record the release status, the source of the type-check result and this response. | `PROVENANCE.json:3`, `PROVENANCE.json:7`, `PROVENANCE.json:41` |
| Major 1 · Archive | Identify the manuscript, its date and the limits of the checks. | `.zenodo.json:11–13` |
| Major 1 · Citation and history | Date the release and identify the manuscript as version 1.0.0. | `CITATION.cff:5`, `CITATION.cff:10`, `CITATION.cff:18`, `CHANGELOG.md:1–10` |
| Major 1 · Paper and formal sources | Date the paper and identify the type check of the unchanged modules. | `paper.tex:22`, `paper.tex:374–395`, `formal/README.md:3–8` |
| Minor 1 | The abstract points to Section 2.2. On 2026-12-22 all eight modules passed type checking with the official release of Lean 4.35.0. For each of the four main declarations Lean reported only `propext`, `Classical.choice` and `Quot.sound`. The formal proofs concern heights and comparison tables. The coordinate correspondence, degrees, flips, shortest distances and D, C, H and K have paper proofs. | `paper.tex:39`, `paper.tex:374–395`, `README.md:88–93`, `README.md:163–166`, `formal/README.md:3–5`, `VERIFICATION-RECORD.md:18–31` |
| Minor 2 | Connect all eleven letter labels to the claim index before subsection M. | `paper.tex:50–51` |
| Minor 3 | Supply author initials and years for Bigdeli and Lubiw (2022) and Francis and Marsault (2023). | `paper.tex:733`, `paper.tex:737` |
| Minor 4 | Distinguish the definition on printed page 280 from the result locations checked in the authors' versions. | `paper.tex:329–330`, `paper.tex:337–340` |
| Minor 5 | Identify OpenAI Codex and Anthropic's Claude, including Claude Fable and the independent reader Claude Opus 5.6. Distinguish recorded roles from missing version numbers. | `paper.tex:399–407`, `README.md:110–113`, `README.md:122–129`, `README.md:176–187`, `VERIFICATION-RECORD.md:33–52` |
| Minor 6 | Specify that the first source table lists three boards, including the zero-capacity example. | `VERIFICATION-RECORD.md:60–61` |
| Minor 7 | Explain the internal project label in the namespace. Renaming it would change the eight original modules. | `formal/README.md:7–8` |
| Minor 8 | List both licenses and retain CC BY 4.0 for the manuscript. The license notice explains which files each covers. | `CITATION.cff:9`, `CITATION.cff:17`, `LICENSE-NOTICE.txt:3–8` |
| Minor 9 | Keep `publication_type` as `article` following the [published metadata for *Minimization windows for balanced complete bilayers on seven and eight points*](https://github.com/tkmt-lab/bilayer-window-seven-eight/blob/a90bb4e4fbf31f79179fa48a04c2f80351278d04/.zenodo.json#L4). The description explicitly states that the manuscript has had no external peer review. | `.zenodo.json:3–4`, `.zenodo.json:11` |

## Follow-up on prior work and AI use

| Topic | Change | Location |
| --- | --- | --- |
| Q and S | Credit both steps in the proof of Gopalan et al., Lemma 4.9. A cycle freezes its literals and a source among differing true literals permits a flip. Explain why Q needs acyclicity only on the difference on each descent. Retain Lemma 4.3 for distance within a component. | `paper.tex:122–128`, `paper.tex:265–306`, `claims.json:79` |
| R | Separate the shuffle count that follows from Q from the construction realizing every shuffle on a single board for each pair of mark counts. | `paper.tex:207–209`, `README.md:95–108` |
| Lattice moves | Compare Propp's class pushes and Felsner and Knauer's contraction of rigid edges with a flip changing one comparison. | `paper.tex:308–318`, `paper.tex:745–750` |
| Integer systems | Cite Kimura and Suzuki on target-relative monotone paths for systems with at most two variables per inequality. | `paper.tex:320–325`, `paper.tex:751–753` |
| Lattice paths | Cite Caputo et al. for width-one flips and the distance formula for rectangles with prescribed edges. | `paper.tex:342–346`, `paper.tex:754–756` |
| Search limits | Record the further review and identify the two unread ECCC reports. Leave priority open. | `paper.tex:355–365`, `README.md:95–108`, `README.md:168–174`, `claims.json:204`, `PROVENANCE.json:5` |
| AI disclosure | Credit Codex for the derivations, proof drafts, Lean sources, computations and writing. Record literature review by Codex and Claude, selection by Claude Fable and the separate reading by Claude Opus 5.6. Keep responsibility with the author. | Minor 5 above and `.zenodo.json:11` |
| Typesetting | Start the fourteen references on a separate page, rebuild the PDF and refresh the file digests. | `paper.tex:711–713`, `paper.pdf`, `MANIFEST.sha256` |
| Pairwise reachability | Cite Pitman (2011), Lemma 8, Corollary 9 and Theorem 10, and Scharpfenecker (2017), proof of Theorem 43. Explain why Pitman's path for binary clauses preserves the endpoint units in Q. | `paper.tex:122–128`, `paper.tex:284–300`, `paper.tex:758–763`, `claims.json:79` |
| Lean assumptions | State the height bound for encoding and positive capacities for the component bound. Match step names in the comments to the paper. | `formal/README.md:15–33`, `paper.tex:380–395`, `claims.json:84` |
| Checked files | Compare the module, script and toolchain hashes with the inputs to the type check. | `PROVENANCE.json:8–19`, `check_packet.py:182–187` |

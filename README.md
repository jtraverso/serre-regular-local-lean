# Finite Projective Dimension of the Residue Field and Regularity

Juan Pablo Traverso Gianini · Research note · December 3, 2026

[English research note](01_manuscript/note-en.pdf) · [Markdown](01_manuscript/note-en.md) · [LaTeX](01_manuscript/note-en.tex)

[Source manifest](source-map.json) records the theorem's transitive project sources extracted from E11 revision R261. The manuscript describes the precise statement and the relationship between the formal development and the mathematical result.

## Reproduction

The extracted proof uses Lean 4.35.0. Run lake exe cache get, followed by
lake build Solution Challenge. The Challenge contains a statement-only hole
for Comparator. The Solution endpoint is checked during compilation.
The repository includes the pinned Palomar preflight workflow.

Run lake env lean AxiomAudit.lean after the build to inspect the solution theorem.

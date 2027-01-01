# One difference: Lean proofs

Lean 4 proofs for the article *Ami visszaér az elejére* (*What Comes Back to Its Beginning*) by Gábor Molnár.

- `Spek/Kor.lean`: the main theorem, out (`oda`) and back (`vissza`), and the existence of a model (`letezik`)
- `Spek/TukorZart.lean`: the two complete rows of pillars
- `Spek/OtodikUt.lean`: the equivalence of the five paths
- `Spek/HarmadikTag.lean`: the remark x₃ ≠ 0 and the backward ratio

Also included, for the article *Prime-free rays in every open angular sector: primes on the Molnár diagram* (doi:10.5281/zenodo.25865409; Hungarian version 1: doi:10.5281/zenodo.25828674):

- `Spek/PrimmentesSugar.lean`: the algebraic core of prime-freeness of the Wythoff rows singled out by congruences (`wythoff_primmentes`)
- `Spek/WythoffPrimitivEgesz.lean`: at most five consecutive Wythoff rows are primitive, and five occurs
- `Spek/MinuszEgyGeneral.lean`: starting from a single integer k, with addition and multiplication only, every integer is reached exactly when k = −1 (`csak_minusz_egy`)

Not yet in an article:

- `Spek/PrimLanc.lean`: prime chains along the left-over numbers; the step determines the possible length, and there is no infinite chain of primes

Each file names who contributed the statement and the proof. The machine proofs were written by Opus (Claude, Anthropic).

Build: `lake exe cache get && lake build` (Lean 4.38.0-rc1, Mathlib v4.38.0-rc1).

Copyright 2026 Gábor Molnár. Licensed under the Apache License, Version 2.0; see `LICENSE`.

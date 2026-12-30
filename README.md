# One difference: Lean proofs

Lean 4 proofs for the article *Ami visszaér az elejére* (*What Comes Back to Its Beginning*) by Gábor Molnár.

- `Spek/Kor.lean`: the main theorem, out (`oda`) and back (`vissza`), and the existence of a model (`letezik`)
- `Spek/TukorZart.lean`: the two complete rows of pillars
- `Spek/OtodikUt.lean`: the equivalence of the five paths
- `Spek/HarmadikTag.lean`: the remark x₃ ≠ 0 and the backward ratio

Each file names who contributed the statement and the proof. The machine proofs were written by Opus (Claude, Anthropic).

Build: `lake exe cache get && lake build` (Lean 4.38.0-rc1, Mathlib v4.38.0-rc1).

Copyright 2026 Gábor Molnár. Licensed under the Apache License, Version 2.0; see `LICENSE`.

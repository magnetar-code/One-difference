# One difference: Lean proofs

Lean 4 proofs for the articles of Gábor Molnár on one difference, two directions, one invariant. Every file here belongs to a published article and, unless noted otherwise, is also attached to its Zenodo record. A file used by several articles is listed at each of them.

### What Comes Back to Its Beginning (*Ami visszaér az elejére*), doi:10.5281/zenodo.25799034

- `Kor`: the main theorem, out (`oda`) and back (`vissza`), and the existence of a model (`letezik`)
- `TukorZart`: the two complete rows of pillars
- `OtodikUt`: the equivalence of the five paths
- `HarmadikTag`: the remark x₃ ≠ 0 and the backward ratio
- supporting files: `EgyASorrendbol`, `HetesMaximum`, `IdotengelyCsalad`, `IdotengelyLogaritmus`, `KetOra`, `KozosVisszafejtes`, `Mertekegyseg`, `MinuszEgy`, `NegyMegfigyelo`, `PillerSzam`, `Spektrum`, `TukorPiller`, `Valasztasok`

### Prime-free rays in every open angular sector: primes on the Molnár diagram, doi:10.5281/zenodo.25871835

- `PrimmentesSugar`: the algebraic core of prime-freeness of the Wythoff rows singled out by congruences (`wythoff_primmentes`)
- `WythoffSuruseg`: the exact natural density δ_M of the prime-free primitive rows (`tetel_2b`, `tetel_2b_arany`) and φ(M)·δ_M for the family with unit multipliers (`tetel_2c`, `tetel_2c_primmentes`, `tetel_2c_diszjunkt`) (Theorem 2 (b) and (c)) ¹
- `WythoffSzektor`: different rows have different limiting directions (`tetel_1`, Theorem 1); every open angular sector contains infinitely many prime-free primitive rows and infinitely many rows with a prime (`tetel_3`, Theorem 3) ¹
- `LucasPrimKapu`: the index rule of the Lucas primes along the two branches of the invariant (`tetel_4`, Theorem 4) and the prime gate (`tetel_5_1`, `tetel_5_2`, `tetel_5_3`, Theorem 5) ¹
- `WythoffPrimitivEgesz`: at most five consecutive Wythoff rows are primitive, and five occurs
- `MinuszEgyGeneral`: starting from a single integer k, with addition and multiplication only, every integer is reached exactly when k = −1 (`csak_minusz_egy`)
- `PrimLanc`: prime chains along the left-over numbers; the step determines the possible length, and there is no infinite chain of primes (Theorem 7)
- `PrimLancEros`: every orbit starts at a unique pillar (Theorem 6); on every orbit every residue occurs infinitely often, there are prime-free runs of any length, and no finite set of primes covers an orbit (Theorem 8)
- `PrimLancSuruseg`: the residue frequencies along an orbit never settle, modulo any M ≥ 2 (Theorem 9)

¹ Written on 1–2 January 2027, after version 3 of the article, and not attached to its Zenodo record. Version 3 says that Theorem 2 (b) and (c) are not in Lean; with these files all nine theorems are.

### One difference, one open rule: the two-directional Fibonacci–Lucas sequence and the Molnár diagram, doi:10.5281/zenodo.25200521

`EgysegTetel`, `Metszet`, `SzorzoValos`, `Tetel16`, `TukorPar`

### One step, two directions, one time axis: the left-over numbers of the Molnár diagram, doi:10.5281/zenodo.25692112

`EgeszTerfogat`, `EgysegTetel`, `EgySzabalyTagulas`, `Gerinc`, `HetesMaximum`, `IdoKezdete`, `IdotengelyCsalad`, `IdotengelyEntropia`, `IdotengelyFeny`, `IdotengelyKozvetlen`, `IdotengelyLogaritmus`, `IdotengelyVegpont`, `Kenyszer`, `Metszes`, `PellPiller`, `PillerOra`, `SzorzoValos`, `TukorPar`

### One difference, two directions, one invariant: time, light and space, doi:10.5281/zenodo.25698728

`Alapok`, `AranyAxioma`, `EgeszTerfogat`, `EgysegTetel`, `EgySzabalyTagulas`, `FoTetel`, `FuzioMegfordit`, `Gerinc`, `HaromPiller`, `HetesMaximum`, `HorizontSzamlalas`, `HorizontTortenet`, `IdotengelyCsalad`, `IdotengelyFeny`, `IdotengelyLogaritmus`, `IdotengelyVegpont`, `KetMozgas`, `Metszes`, `MiertElso`, `NevTetel`, `Paritas`, `Peldanyszam`, `SzerepCsere`, `TerfogatPontok`, `TermikusFordulat`, `Visszafejtes`

### Out, in, out: the same light clock on both sides of a black-hole horizon, doi:10.5281/zenodo.25787450

- `HorizonStep` (Theorems 1–5), `FenyOra` (Theorems 6–8), `Behullo` (Theorem 9)

### One number recovers the position: the cross-ratio of the two directions, doi:10.5281/zenodo.25286558

- `KettosviszonyAblak`: the window theorem (attached to the record as `Ablak.lean`)
- `KettosviszonyMinuszFel`: the case t = −1/2 (attached as `MinuszFel.lean`)
- `KettosviszonyMinimalpolinom`: the minimal-polynomial theorem and the theorem for integer rules
- `KettosviszonyNegativHatar`, `KettosviszonyPozitivHatar`: the two sharp boundaries

### The heptagon and the plastic number at the negative boundary of the cross-ratio, doi:10.5281/zenodo.25327484

`KettosviszonyAblak`, `KettosviszonyNegativHatar`, `KettosviszonyHetszogCsalad`, `KettosviszonyKetindexes`, `KettosviszonyRho`

### Crystal and vortex: two pictures of one Zeckendorf code, doi:10.5281/zenodo.25378013

`KristalyOrveny`, `KristalyOrvenyOk`, `KristalyOrvenyOsztaly`, `KristalyOrvenySuruseg`, `Utszam`

### A sharp rigidity theorem at the golden angle: a converse for the Molnár diagram, doi:10.5281/zenodo.25528435

`AranyszogInverz`, `AranyszogInverzEles`, `AranyszogInverzHatar`

### Only the first step can fail: a sharp constant for the metallic recurrences, doi:10.5281/zenodo.25641104

`FemesInverz3`

### Where the golden ratio hides in the five-residue walk, doi:10.5281/zenodo.25584357

`Goldwalk` (the GOLDWALK model is Chloe Jane Tully's)

### Why five and six residues share the golden ratio, doi:10.5281/zenodo.25585552

`FiveSix` (the GOLDWALK model is Chloe Jane Tully's)

## Notes

Each file names who contributed the statement and the proof. The machine proofs were written by Opus (Claude, Anthropic).

All files are in the folder `Spek`. Some of them were first compiled with an earlier version of Lean; here they all compile together with one version. In the cross-ratio files only the import names differ from the attached ones.

Build: `lake exe cache get && lake build` (Lean 4.38.0-rc1, Mathlib v4.38.0-rc1).

Copyright 2026–2027 Gábor Molnár. Licensed under the Apache License, Version 2.0; see `LICENSE`.

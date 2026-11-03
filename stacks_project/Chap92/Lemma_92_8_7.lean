/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.Henselization
import StacksCheckRecall

/-!
# Cotangent complex of (strict) henselizations

For a local homomorphism of local rings `A → B`, the transitivity maps identify
`L_{Bh/Ah}` and `L_{Bh/A}` with `L_{B/A} ⊗^L_B Bh` in `D(Bh)`, and likewise
for strict henselizations in `D(Bsh)`.
-/

open Algebra.CotangentComplex
open CategoryTheory

universe u

/- Lemma 92.8.7. Henselization of a local homomorphism identifies
`L_{Bh/Ah}` with `L_{B/A} ⊗^L_B Bh` in `D(Bh)`. -/

/- The first canonical comparison identifies `L_{Bh/A}` with the derived scalar
extension of `L_{B/A}`. -/

/- The second canonical comparison identifies `L_{Bh/Ah}` with `L_{Bh/A}`. -/

/- Strict henselization gives the analogous identification in `D(Bsh)`. -/

/- The first strict henselization comparison identifies `L_{Bsh/A}` with the
derived scalar extension of `L_{B/A}`. -/

/- The second strict henselization comparison identifies `L_{Bsh/Ash}` with
`L_{Bsh/A}`. -/


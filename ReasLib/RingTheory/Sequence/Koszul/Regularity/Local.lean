/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.RingTheory.Sequence.QuasiRegular.MaximalIdeal
public import ReasLib.RingTheory.Sequence.QuasiRegular.Regularity
import Mathlib.Tactic.CrossRefAttribute

/-!
# Koszul regularity over Noetherian local rings

For a finite family in the maximal ideal, the regular, Koszul-regular, `H₁`-regular, and
quasi-regular conditions agree on a nonzero finite module.

@stack 09CC
-/

@[expose] public section

noncomputable section

universe u

namespace RingTheory.Sequence.Regularity

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

end RingTheory.Sequence.Regularity

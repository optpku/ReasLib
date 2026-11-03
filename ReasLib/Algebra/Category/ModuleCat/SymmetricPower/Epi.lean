/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Epimorphisms and symmetric powers in `ModuleCat`

This leaf records the quotient-preserving part of the symmetric-power functor independently of
the exact sequences that use it.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace ModuleCat.symmetricPower

variable {R : Type u} [CommRing R]

end ModuleCat.symmetricPower

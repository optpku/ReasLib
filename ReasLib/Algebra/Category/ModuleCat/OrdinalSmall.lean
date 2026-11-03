/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Factorization
public import ReasLib.Algebra.Category.ModuleCat.FilteredColimit.Mono
public import ReasLib.CategoryTheory.Limits.Colimit.Representable
public import ReasLib.CategoryTheory.MorphismProperty.OrdinalSmall
public import ReasLib.SetTheory.Ordinal.Cofinality
public import Mathlib.SetTheory.Cardinal.HasCardinalLT
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ordinal-small modules

This leaf specializes ordinal smallness to monomorphism diagrams in `ModuleCat`.  The source is a
bundled module, and its submodule lattice supplies the cardinal bound controlling stabilization
of the inverse-image submodules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace ModuleCat.OrdinalSmall

variable {R : Type u} [Ring R]

/-- The inverse image in `M` of the range of the `j`th coprojection into the colimit. -/
noncomputable def stagePreimage {α : Ordinal.{max u v}}
    (B : α.ToType ⥤ ModuleCat.{max u v} R)
    {M : ModuleCat.{max u v} R} (f : M ⟶ colimit B) (j : α.ToType) :
    Submodule R M :=
  Factorization.preimage (colimit.ι B j) f

end ModuleCat.OrdinalSmall

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.DeformationSituation
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.CategoryTheory.Fibered.InSets.Forgetful
public import ReasLib.AlgebraicGeometry.GroupoidsOver.GlobalSections.BaseChange

/-!
# The global-sections functor and its associated category fibred in groupoids

The source functor sends `T/S` to the global sections `Γ(W_T, F_T)`. The associated
category fibred in groupoids over `Over (Spec (CommRingCat.of Λ))` is the discrete Grothendieck construction of
that set-valued presheaf, forgotten from sets to groupoids.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TypeCat
open AlgebraicGeometry
open FiberedCategoryOver
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.GlobalSections

variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ]
variable {W : Scheme.{u}} (w : W ⟶ Spec (CommRingCat.of Λ))
variable (F : W.Modules)

end AlgebraicGeometry.GroupoidsOver.GlobalSections

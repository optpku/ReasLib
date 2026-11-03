/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Endomorphism
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Lifts
public import ReasLib.CategoryTheory.Fibered.Groupoids.Lifts
public import ReasLib.AlgebraicGeometry.GroupoidsOver.InfinitesimalDeformation

/-!
# Infinitesimal and tangent maps along a 1-morphism

A 1-morphism of categories fibred in groupoids over `(Sch/S)_fppf` induces
A-linear maps on `Inf_x(M)` and `T_x(M)` by the functoriality of lift
categories along the identity square of `A[M] ⟶ A`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor

open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}
variable {A : CommRingCat.{u}} {σA : Spec A ⟶ S}

section Along

variable {X Y : GroupoidsOver S}

end Along

section Congruence

variable {X : GroupoidsOver S}

end Congruence

end AlgebraicGeometry.GroupoidsOver

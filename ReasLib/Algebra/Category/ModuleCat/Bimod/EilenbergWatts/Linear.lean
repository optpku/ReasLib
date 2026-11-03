/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.TensorProduct.Maps
public import ReasLib.Algebra.Category.ModuleCat.Bimod.TensorProduct
public import ReasLib.Algebra.Category.ModuleCat.Bimod.RelativeTensor.ModuleFunctor
public import ReasLib.Algebra.Category.ModuleCat.Bimod.RelativeTensor.Functor

/-!
# Linear Eilenberg--Watts functors

This module owns the admissible-functor category and the coefficient-to-tensor-functor
construction for commuting module actions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open Module.Bimodule Module.Bimodule.RelativeTensor
open scoped ModuleCat.Algebra TensorProduct

noncomputable section

universe u

namespace ModuleCat
namespace EilenbergWatts

section General

variable (R A B : Type u)
variable [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- A functor between right-module categories is admissible when it is `R`-linear, right exact,
and preserves all coproducts indexed by a type in its universe. -/
structure Admissible
    (F : ModuleCat.{u} Aᵐᵒᵖ ⥤ ModuleCat.{u} Bᵐᵒᵖ) : Prop where
  linear : Functor.Linear R F
  rightExact : rightExactFunctor (ModuleCat Aᵐᵒᵖ) (ModuleCat Bᵐᵒᵖ) F
  preservesDirectSums : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) F

/-- Construct an admissibility witness from its three defining properties. -/
def Admissible.of (F : ModuleCat.{u} Aᵐᵒᵖ ⥤ ModuleCat.{u} Bᵐᵒᵖ)
    (linear : Functor.Linear R F)
    (rightExact : rightExactFunctor (ModuleCat Aᵐᵒᵖ) (ModuleCat Bᵐᵒᵖ) F)
    (preservesDirectSums : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) F) :
    Admissible R A B F :=
  { linear := linear, rightExact := rightExact, preservesDirectSums := preservesDirectSums }

/-- The full category of admissible `R`-linear module functors. -/
abbrev FunctorCategory :=
  ObjectProperty.FullSubcategory
    (fun F : ModuleCat.{u} Aᵐᵒᵖ ⥤ ModuleCat.{u} Bᵐᵒᵖ ↦ Admissible R A B F)

end General

variable (R A B : Type u)
variable [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- The coefficient-ring equivalence from `A ⊗[R] Bᵐᵒᵖ` to `A ⊗[R] B`. -/
noncomputable def commutativeCoefficientEquiv :
    A ⊗[R] Bᵐᵒᵖ ≃+* A ⊗[R] B :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[R] A)
    (AlgEquiv.toOpposite R B).symm).toRingEquiv

end EilenbergWatts
end ModuleCat

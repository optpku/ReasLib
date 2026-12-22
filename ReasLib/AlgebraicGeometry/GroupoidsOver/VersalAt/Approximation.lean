/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.AlgebraicGeometry.GroupoidsOver.FormalObject.ResiduePredeformation
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Residue
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Functor
public import ReasLib.CategoryTheory.Functor.IsomorphismClasses
public import ReasLib.AlgebraicGeometry.GroupoidsOver.FormalObject.Approximation
public import ReasLib.AlgebraicGeometry.GroupoidsOver.VersalAt
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Completion
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LimitPreservingOnObjects
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.RingTheory.Regular.GRing

/-! # Finite-type versal approximations of formal objects -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor IsLocalRing
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

open AlgebraicGeometry.Groupoids.Hom
open FiberedCategoryOver.Groupoids

/-- Canonical morphism `Spec(𝒪_{U,u0} ⧸ m_{u0}^{n+1}) ⟶ U`. -/
def fromSpecStalkPow {U : Scheme.{u}} (u0 : U) (n : ℕ) :
    Spec (CommRingCat.of
        (U.presheaf.stalk u0 ⧸ maximalIdeal (U.presheaf.stalk u0) ^ (n + 1))) ⟶
      U :=
  Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (maximalIdeal (U.presheaf.stalk u0) ^ (n + 1)))) ≫
    U.fromSpecStalk u0

/-- Restriction morphism `Spec(𝒪_{U,u0} ⧸ m_{u0}^{n+1}) ⟶ U` in `Over S`. -/
def fromSpecStalkPowOverHom {S U : Scheme.{u}} (hU : U ⟶ S) (u0 : U) (n : ℕ) :
    Over.mk (fromSpecStalkPow u0 n ≫ hU) ⟶ Over.mk hU :=
  Over.homMk (fromSpecStalkPow u0 n) rfl

/-- Restriction of `x` along `Spec(𝒪_{U,u0} ⧸ m_{u0}^{n+1}) ⟶ U`. -/
def restrictToStalkPow {S : Scheme.{u}} {X : GroupoidsOver S} {U : Scheme.{u}}
    (hU : U ⟶ S) (x : X.total) (hx : X.p.obj x = Over.mk hU) (u0 : U) (n : ℕ) :
    X.total :=
  IsPreFibered.pullbackObj hx (fromSpecStalkPowOverHom hU u0 n)

namespace ApproximateVersal

variable {S : Scheme.{u}} [IsLocallyNoetherian S] {X : GroupoidsOver S}
variable {ξ : FormalObject X}

end ApproximateVersal

end AlgebraicGeometry.GroupoidsOver

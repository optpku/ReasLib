/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.FormalObject.Versal
public import ReasLib.AlgebraicGeometry.GroupoidsOver.VersalAt.Approximation
public import stacks_project.Chap98.Lemma_98_12_7
public import stacks_project.Chap98.Definition_98_13_1_Versal

/-! # Compatibility checks for finite-type versal approximation -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor IsLocalRing
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

#check (AlgebraicGeometry.GroupoidsOver.fromSpecStalkPow :
  ∀ {U : Scheme.{u}} (u0 : U) (n : ℕ),
    Spec (CommRingCat.of
        (U.presheaf.stalk u0 ⧸ maximalIdeal (U.presheaf.stalk u0) ^ (n + 1))) ⟶
      U)

#check (AlgebraicGeometry.GroupoidsOver.fromSpecStalkPowOverHom :
  ∀ {S U : Scheme.{u}} (hU : U ⟶ S) (u0 : U) (n : ℕ),
    Over.mk (fromSpecStalkPow u0 n ≫ hU) ⟶ Over.mk hU)

#check (AlgebraicGeometry.GroupoidsOver.restrictToStalkPow :
  ∀ {S : Scheme.{u}} {X : GroupoidsOver S} {U : Scheme.{u}}
    (hU : U ⟶ S) (x : X.total) (hx : X.p.obj x = Over.mk hU) (u0 : U) (n : ℕ),
    X.total)

variable {S : Scheme.{u}} [IsLocallyNoetherian S] {X : GroupoidsOver S}
variable {ξ : FormalObject X}

end AlgebraicGeometry.GroupoidsOver

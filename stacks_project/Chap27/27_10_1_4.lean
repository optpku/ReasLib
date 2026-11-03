/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.GlobalSections

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry DirectSum

universe u v

#check (@AlgebraicGeometry.ProjTwistGlobalSections.degree :
  ∀ {A : Type u} {sigma : Type v} [CommRing A] [SetLike sigma A]
      [AddSubgroupClass sigma A] (calA : Nat → sigma) [GradedRing calA]
      (P : AlgebraicGeometry.ProjTwistFamily calA) (n : Nat), Type u)

/- 27.10.1.4: for `X = Proj(𝒜)`, multiplication of the chosen twists induces the displayed map
`(⨁ n : ℕ, Γ(X, 𝒪_X(n))) × (⨁ m : ℤ, Γ(X, F(m))) ⟶ ⨁ m : ℤ, Γ(X, F(m))`. -/


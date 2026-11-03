/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Multiplication
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

universe u v

#check
  (AlgebraicGeometry.ProjTwistFamily :
    forall {A : Type u} {sigma : Type v} [CommRing A] [SetLike sigma A]
      [AddSubgroupClass sigma A] (calA : Nat -> sigma) [GradedRing calA],
      Type (u + 1))

#check
  (AlgebraicGeometry.ProjTwistFamily.twist :
    forall {A : Type u} {sigma : Type v} [CommRing A] [SetLike sigma A]
      [AddSubgroupClass sigma A] {calA : Nat -> sigma} [GradedRing calA],
      AlgebraicGeometry.ProjTwistFamily calA -> Int ->
        (AlgebraicGeometry.Proj calA).Modules)

#check
  (AlgebraicGeometry.ProjTwistFamily.twist_def :
    forall {A : Type u} {sigma : Type v} [CommRing A] [SetLike sigma A]
      [AddSubgroupClass sigma A] {calA : Nat -> sigma} [GradedRing calA]
      (P : AlgebraicGeometry.ProjTwistFamily calA) (n : Int),
      P.twist n = P n)

/- 27.10.1.2: for `X = Proj(calA)`, multiplication on an integral twist family induces
`O_X(n) ⊗ F(m) ⟶ F(n + m)`, where `F(m) = F ⊗ O_X(m)`. -/


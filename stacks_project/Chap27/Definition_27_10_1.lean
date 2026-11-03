/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Basic
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

universe u v

variable {A : Type u} {sigma : Type v} [CommRing A] [SetLike sigma A] [AddSubgroupClass sigma A]
  {calA : Nat -> sigma} [GradedRing calA]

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

/- Definition 27.10.1: Let `X = Proj(S)`. The sheaf `O_X(n)` is the module sheaf
associated to the grading shift `S(n)`, and the twist of a module sheaf `F` is
`F(n) = F tensor O_X(n)`. Here `P` is the explicitly supplied family of these associated
module sheaves. -/

#check
  (AlgebraicGeometry.ProjTwistFamily.twist_def :
    forall (P : AlgebraicGeometry.ProjTwistFamily calA) (n : Int),
      AlgebraicGeometry.ProjTwistFamily.twist P n = P n)

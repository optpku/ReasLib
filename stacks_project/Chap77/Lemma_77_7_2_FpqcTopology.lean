/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sites.Fpqc
public import stacks_project.Chap77.«77_7_1_1_IsomorphismFunctor»

/-!
# Fpqc site of schemes over an algebraic space

The fpqc covering families of schemes over an algebraic space `B` are the
families whose images under the forgetful functor to schemes over `S` cover
for `Scheme.fpqcTopology.over S`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

open AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} (B : AlgebraicSpace S)

#check (AlgebraicGeometry.AlgebraicSpace.SchemeOver.fpqcPrecoverage B :
  Precoverage (SchemeOver B))

#check (AlgebraicGeometry.AlgebraicSpace.SchemeOver.fpqcTopology B :
  GrothendieckTopology (SchemeOver B))

variable {ι : Type u} {U : SchemeOver B} {V : ι → SchemeOver B}
variable {f : ∀ i, V i ⟶ U}


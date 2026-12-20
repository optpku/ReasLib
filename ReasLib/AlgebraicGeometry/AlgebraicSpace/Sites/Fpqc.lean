/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeOver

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

namespace AlgebraicGeometry.AlgebraicSpace.SchemeOver

/-- The fpqc precoverage on schemes over an algebraic space `B`: a family covers
if its image under the forgetful functor to schemes over `S` covers for
`Scheme.fpqcTopology.over S`. -/
def fpqcPrecoverage {S : Scheme.{u}} (B : AlgebraicSpace S) :
    Precoverage (SchemeOver B) :=
  (Scheme.fpqcTopology.over S).toPrecoverage.comap
    (CostructuredArrow.proj (ofOverFunctor S) B)

/-- The fpqc Grothendieck topology on the category of schemes over an algebraic
space `B`. -/
def fpqcTopology {S : Scheme.{u}} (B : AlgebraicSpace S) :
    GrothendieckTopology (SchemeOver B) :=
  (fpqcPrecoverage B).toGrothendieck

end AlgebraicGeometry.AlgebraicSpace.SchemeOver

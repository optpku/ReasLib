/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.GradedObject.Monoid
public import ReasLib.CategoryTheory.GradedObject.Total.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Reindex
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Presentation
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Underlying
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Presentation

/-!
# Total twist algebras

This file defines explicit presentations of the integral and nonnegative total twist algebras
on a projective spectrum, together with their comparison map.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjSpec

/-- The naturally graded family formed by the nonnegative twists of an integral twist
algebra. -/
def nonnegativeTwists (A : Scheme.Hom.AbsoluteProjModel)
    (twists : @ProjTwistAlgebra A.ring A.grade A.ring.commRing A.gradeSetLike
      A.gradeAddSubgroupClass A.grading A.grading_inst) : GradedObject ℕ A.proj.Modules :=
  fun n : ℕ ↦
    @ProjTwistAlgebra.actualTwist A.ring A.grade A.ring.commRing A.gradeSetLike
      A.gradeAddSubgroupClass A.grading A.grading_inst twists (n : ℤ)

namespace TwistTotals

end TwistTotals

end AlgebraicGeometry.ProjSpec

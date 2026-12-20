/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Total
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Basic
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Construction

/-!
# The Proj--Spec diagram

This file packages the tail model, schemes, morphisms, and relative-spectrum presentations
in the comparison between a nonnegatively graded ring and its tail algebra.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjSpec

/-- The additive tail `A_{≥ d}` of an explicit nonnegatively graded ring. -/
def tail (A : Scheme.Hom.AbsoluteProjModel) (d : ℕ) : Submodule ℤ A.ring :=
  ⨆ n : {n : ℕ // d ≤ n},
    Submodule.span ℤ (@SetLike.coe A.grade A.ring A.gradeSetLike (A.grading n))

/-- The canonical open `Spec(A) ∖ V(A₊)` attached to an explicit graded model. -/
def puncturedSpectrum (A : Scheme.Hom.AbsoluteProjModel) :
    (AlgebraicGeometry.Spec A.ring).Opens :=
  Scheme.Modules.idealComplementOpens
    (@HomogeneousIdeal.toIdeal ℕ A.grade A.ring inferInstance A.gradeSetLike
      A.gradeAddSubgroupClass.toAddSubmonoidClass A.grading inferInstance inferInstance
      A.grading_inst
      (@HomogeneousIdeal.irrelevant ℕ A.grade A.ring inferInstance
        inferInstance inferInstance inferInstance inferInstance A.gradeSetLike
        A.gradeAddSubgroupClass.toAddSubmonoidClass A.grading A.grading_inst))

/-- The morphism `Proj(B) ⟶ Proj(A)` induced by a graded map whose natural domain is all of
`Proj(B)`. -/
def fullProjMap {A B : Scheme.Hom.AbsoluteProjModel}
    (ψ : @GradedRingHom ℕ A.ring B.ring A.grade B.grade inferInstance inferInstance
      A.gradeSetLike B.gradeSetLike A.grading B.grading)
    (hψ :
      @projMapDomain A.ring B.ring A.grade B.grade
        inferInstance A.gradeSetLike A.gradeAddSubgroupClass
        inferInstance B.gradeSetLike B.gradeAddSubgroupClass
        A.grading B.grading A.grading_inst B.grading_inst ψ = ⊤) :
    B.proj ⟶ A.proj :=
  (Scheme.topIso B.proj).inv ≫ (B.proj.isoOfEq hψ.symm).hom ≫
    @projMapMap A.ring B.ring A.grade B.grade
      inferInstance A.gradeSetLike A.gradeAddSubgroupClass
      inferInstance B.gradeSetLike B.gradeAddSubgroupClass
      A.grading B.grading A.grading_inst B.grading_inst ψ

namespace Construction

end Construction

namespace Diagram

end Diagram

end AlgebraicGeometry.ProjSpec


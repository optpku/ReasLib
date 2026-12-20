/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.Twist
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Presentation

/-!
# Affine restrictions of maps between relative projective spectra

This file records the restriction of a relative projective-spectrum map over an affine open of
the base and the comparison with the corresponding map of absolute projective spectra.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry

namespace Scheme.Hom.AbsoluteProjModel

/-- The subtype of elements in degree `d` of an explicit graded-ring model. -/
def homogeneousPiece (D : AbsoluteProjModel) (d : ℕ) : Type u :=
  { x : D.ring //
    x ∈ @SetLike.coe D.grade D.ring D.gradeSetLike (D.grading d) }

/-- The type of graded ring homomorphisms between two explicit graded-ring models. -/
abbrev GradedHom (D E : AbsoluteProjModel) :=
  @GradedRingHom ℕ D.ring E.ring D.grade E.grade inferInstance inferInstance
    D.gradeSetLike E.gradeSetLike D.grading E.grading

/-- The type of chosen integral-twist presentations attached to an explicit graded-ring model. -/
abbrev TwistPresentation (D : AbsoluteProjModel) :=
  @ProjTwistPresentation D.ring D.grade inferInstance D.gradeSetLike
    D.gradeAddSubgroupClass D.grading D.grading_inst

namespace GradedHom

/-- The degreewise additive homomorphism underlying a graded homomorphism of explicit models. -/
abbrev gradedAddHom {D E : AbsoluteProjModel} (ψ : D.GradedHom E) (d : ℕ) :=
  @GradedRingHom.gradedAddHom ℕ D.ring E.ring D.grade E.grade inferInstance inferInstance
    D.gradeSetLike E.gradeSetLike D.grading E.grading
    D.gradeAddSubgroupClass.toAddSubmonoidClass
    E.gradeAddSubgroupClass.toAddSubmonoidClass ψ d

/-- The natural open domain of the absolute projective-spectrum map induced by a graded
homomorphism of explicit models. -/
abbrev domain {D E : AbsoluteProjModel} (ψ : D.GradedHom E) :=
  @projMapDomain D.ring E.ring D.grade E.grade
    inferInstance D.gradeSetLike D.gradeAddSubgroupClass
    inferInstance E.gradeSetLike E.gradeAddSubgroupClass
    D.grading E.grading D.grading_inst E.grading_inst ψ

/-- A twist-compatible absolute projective-spectrum map attached to a graded homomorphism of
explicit models and chosen twist presentations. -/
abbrev ProjMap {D E : AbsoluteProjModel} (ψ : D.GradedHom E)
    (PD : D.TwistPresentation) (PE : E.TwistPresentation) :=
  @AlgebraicGeometry.ProjMap D.ring E.ring D.grade E.grade
    inferInstance D.gradeSetLike D.gradeAddSubgroupClass
    inferInstance E.gradeSetLike E.gradeAddSubgroupClass
    D.grading E.grading D.grading_inst E.grading_inst PD PE ψ

namespace ProjMap

/-- The scheme morphism underlying a twist-compatible map between explicit absolute models. -/
abbrev map {D E : AbsoluteProjModel} {ψ : D.GradedHom E}
    {PD : D.TwistPresentation} {PE : E.TwistPresentation} (f : ψ.ProjMap PD PE) :=
  @AlgebraicGeometry.ProjMap.map D.ring E.ring D.grade E.grade
    inferInstance D.gradeSetLike D.gradeAddSubgroupClass
    inferInstance E.gradeSetLike E.gradeAddSubgroupClass
    D.grading E.grading D.grading_inst E.grading_inst PD PE ψ f

/-- The degreewise twist comparison underlying a twist-compatible map between explicit absolute
models. -/
abbrev theta {D E : AbsoluteProjModel} {ψ : D.GradedHom E}
    {PD : D.TwistPresentation} {PE : E.TwistPresentation} (f : ψ.ProjMap PD PE) (n : ℤ) :=
  @AlgebraicGeometry.ProjMap.theta D.ring E.ring D.grade E.grade
    inferInstance D.gradeSetLike D.gradeAddSubgroupClass
    inferInstance E.gradeSetLike E.gradeAddSubgroupClass
    D.grading E.grading D.grading_inst E.grading_inst PD PE ψ f n

end ProjMap

end GradedHom

namespace TwistPresentation

/-- The degreewise actual twist carried by a presentation for an explicit absolute model. -/
abbrev actualTwist {D : AbsoluteProjModel} (P : D.TwistPresentation) (n : ℤ) :=
  @ProjTwistPresentation.actualTwist D.ring D.grade inferInstance D.gradeSetLike
    D.gradeAddSubgroupClass D.grading D.grading_inst P n

end TwistPresentation

end Scheme.Hom.AbsoluteProjModel

section

variable {S X Y : Scheme.{u}}
variable {pX : X ⟶ S} {pY : Y ⟶ S}
variable (P𝒜 : Scheme.Hom.RelativeProjPresentation pX)
variable (Pℬ : Scheme.Hom.RelativeProjPresentation pY)

namespace RelativeProjMap

namespace AffineChartCompatibility

end AffineChartCompatibility

end RelativeProjMap

end

end AlgebraicGeometry

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.FiniteType

/-!
# Finite presentation of relative projective spectra

This module records the affine-model finite-presentation condition for a graded algebra sheaf and
its consequences for a relative projective spectrum and its integral twists.
-/

@[expose] public section

open SheafOfModules.RingedSite

noncomputable section

universe u

namespace SheafOfModules.RingedSite.GradedAlgebraSheaf

namespace FinitePresentationOnAffineModels

end FinitePresentationOnAffineModels

end SheafOfModules.RingedSite.GradedAlgebraSheaf

namespace AlgebraicGeometry.Scheme.RelativeProjTwist.Presentation

variable {S X : Scheme.{u}} {p : X ⟶ S}
variable {𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf} [𝒜.IsCommutative]
variable {A σ : S.affineOpens → Type u}
variable [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
variable [∀ U, AddSubgroupClass (σ U) (A U)]
variable {sectionGrading : ∀ U : S.affineOpens, ℕ → σ U}
variable [∀ U, GradedRing (sectionGrading U)]
variable {P : ∀ U : S.affineOpens, ProjTwistPresentation (sectionGrading U)}

end AlgebraicGeometry.Scheme.RelativeProjTwist.Presentation

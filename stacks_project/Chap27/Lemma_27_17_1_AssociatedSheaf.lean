/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Module
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Module
public import stacks_project.Chap27.Lemma_27_15_5

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace SheafOfModules.RingedSite.GradedModuleSheaf

variable {S : Scheme.{u}}

end SheafOfModules.RingedSite.GradedModuleSheaf

namespace AlgebraicGeometry.RelativeProjTwistPresentation

section

variable {S : Scheme.{u}}
variable (calA : GradedAlgebraSheaf.{u, u} S.sheaf)

namespace RelativeProjTestQuadruple

end RelativeProjTestQuadruple

variable (hqc : ∀ n : ℤ, (calA n).IsQuasicoherent)
variable (A : S.affineOpens → Type u) (σ : S.affineOpens → Type u)
variable [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
variable [∀ U, AddSubgroupClass (σ U) (A U)]
variable (sectionGrading : ∀ U : S.affineOpens, ℕ → σ U)
variable [∀ U, GradedRing (sectionGrading U)]
variable (P : ∀ U : S.affineOpens, ProjTwistPresentation (sectionGrading U))
variable (sectionGradingIso :
  ∀ (U : S.affineOpens) (d : ℕ),
    (calA (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃ sectionGrading U d)
variable (sectionRestrict :
  ∀ ⦃U U' : S.affineOpens⦄,
    (U : S.Opens) ≤ (U' : S.Opens) → sectionGrading U' →+*ᵍ sectionGrading U)
variable (sectionRestrict_spec :
  ∀ ⦃U U' : S.affineOpens⦄ (h : (U : S.Opens) ≤ (U' : S.Opens)),
    ∀ d : ℕ, ∀ x : sectionGrading U' d,
      sectionGradingIso U d
          ((((calA (Int.ofNat d)).val.map (homOfLE h).op).hom)
            ((sectionGradingIso U' d).symm x)) =
        (sectionRestrict h).gradedAddHom d x)
variable (sectionProjDomainTop :
  ∀ ⦃U U' : S.affineOpens⦄ (h : (U : S.Opens) ≤ (U' : S.Opens)),
    projMapDomain (sectionRestrict h) = ⊤)
variable (sectionDegreeZeroIso :
  ∀ U : S.affineOpens,
    sectionGrading U 0 ≃+* S.presheaf.obj (Opposite.op (U : S.Opens)))
variable {X : Scheme.{u}} (π : X ⟶ S)

end

end AlgebraicGeometry.RelativeProjTwistPresentation

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk.Skyscraper
public import ReasLib.Algebra.Module.Graded.DegreeZero
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import stacks_project.Chap27.Lemma_27_8_7_AssociatedSheaf

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe uA uσ

namespace AlgebraicGeometry.Proj

variable {A : Type uA} {σ : Type uσ} [CommRing A] [SetLike σ A]
variable [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {M : Type uA} [AddCommGroup M] [Module A M]
variable (ℳ : ℤ → Submodule ℤ M) [SetLike.GradedSMul 𝒜 ℳ]

/-- The canonical ring map from the degree-zero part of the graded ring to global sections on
`Proj 𝒜`. -/
noncomputable def degreeZeroRingHom :
    𝒜 0 →+* (AlgebraicGeometry.Proj 𝒜).presheaf.obj (op ⊤) :=
  (((Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv ≫
    (AlgebraicGeometry.Proj.toSpecZero 𝒜).appTop).hom)

end AlgebraicGeometry.Proj

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AtlasCoequalizer
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.KernelPair
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Composition

/-! # The represented kernel-pair groupoid of an étale atlas -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {U : Over S}

/-- The representable étale presheaf property of an étale morphism from a scheme to an
algebraic space. -/
theorem atlasEtale (φ : ofOver U ⟶ X) [Etale φ] :
    (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf φ := by
  have hid : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf
      (𝟙 (yoneda.obj U)) := by
    change (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale) (Over.forget S)).presheaf
      (𝟙 (yoneda.obj U))
    exact MorphismProperty.id_mem _ _
  have h := Etale.of_etale (f := φ) (𝟙 (yoneda.obj U)) hid
  change (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf
    (𝟙 (yoneda.obj U) ≫ φ) at h
  simpa only [ofOver, ofFunctor, AlgebraicSpace.functorOfPoints,
    CategoryTheory.Category.id_comp] using h

/-- The kernel-pair pre-relation `R = U ×_X U` of an étale atlas `φ : U ⟶ X`. -/
def atlasRelation (φ : ofOver U ⟶ X) [Etale φ] : Scheme.PreRelation U :=
  kernelPair φ (atlasEtale φ).rep

/-- `atlasRelation φ` is the represented kernel pair of `φ`. -/
theorem atlasRelation_eq (φ : ofOver U ⟶ X) [Etale φ] :
    atlasRelation φ = kernelPair φ (atlasEtale φ).rep :=
  rfl

/-- The kernel pair of an étale atlas is an internal equivalence relation. -/
instance isEquivalenceRelation_atlasRelation (φ : ofOver U ⟶ X) [Etale φ] :
    IsEquivalenceRelation (atlasRelation φ).t (atlasRelation φ).s :=
  isEquivalenceRelation φ (atlasEtale φ)

end AlgebraicGeometry.AlgebraicSpace

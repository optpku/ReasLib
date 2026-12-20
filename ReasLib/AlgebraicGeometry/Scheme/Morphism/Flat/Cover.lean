/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat

/-!
# Open-cover criteria for flat scheme morphisms

This leaf packages the local-on-open-cover and affine-section forms of
mathlib's canonical `AlgebraicGeometry.Flat` morphism property.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}}

set_option linter.checkUnivs false in
/-- Open-cover data witnessing flatness of a scheme morphism. -/
structure FlatOpenCover
    (f : X ⟶ S) where
  /-- The indexing type for target opens. -/
  J : Type v
  /-- The target open cover. -/
  V : J → S.Opens
  /-- The target opens cover `S`. -/
  iSup_eq_top : (⨆ j, V j) = ⊤
  /-- The indexing type for source opens over each target open. -/
  I : J → Type w
  /-- The source open cover over each target open. -/
  U : ∀ j, I j → X.Opens
  /-- The source opens cover the inverse image of the corresponding target open. -/
  iSup_eq_preimage : ∀ j, (⨆ i, U j i) = f ⁻¹ᵁ V j
  /-- Every restricted morphism is flat. -/
  flat_resLE : ∀ j i, ∃ e : U j i ≤ f ⁻¹ᵁ V j, Flat (f.resLE (V j) (U j i) e)

set_option linter.checkUnivs false in
/-- Affine-open-cover data witnessing flatness of a scheme morphism. -/
structure FlatAffineOpenCover
    (f : X ⟶ S) where
  /-- The indexing type for target affine opens. -/
  J : Type v
  /-- The target affine open cover. -/
  V : J → S.Opens
  /-- The target affine opens cover `S`. -/
  iSup_eq_top : (⨆ j, V j) = ⊤
  /-- Every target member is affine. -/
  affine_V : ∀ j, IsAffineOpen (V j)
  /-- The indexing type for source affine opens over each target open. -/
  I : J → Type w
  /-- The source affine open cover over each target open. -/
  U : ∀ j, I j → X.Opens
  /-- The source opens cover the inverse image of the corresponding target open. -/
  iSup_eq_preimage : ∀ j, (⨆ i, U j i) = f ⁻¹ᵁ V j
  /-- Every source member is affine. -/
  affine_U : ∀ j i, IsAffineOpen (U j i)
  /-- The induced ring map on every affine-open pair is flat. -/
  appLE_flat :
    ∀ j i, ∃ e : U j i ≤ f ⁻¹ᵁ V j,
      (CommRingCat.Hom.hom (f.appLE (V j) (U j i) e)).Flat

/-- A flat scheme morphism has the flat open cover consisting of the top opens on the source
and target. -/
def FlatOpenCover.singleton
    (f : X ⟶ S) (hflat : Flat f) : FlatOpenCover.{u, v, w} f where
  J := PUnit
  V := fun _ ↦ ⊤
  iSup_eq_top := by simp
  I := fun _ ↦ PUnit
  U := fun _ _ ↦ ⊤
  iSup_eq_preimage := by simp
  flat_resLE := by
    intro j i
    let e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ (⊤ : S.Opens) := by simp
    letI : AlgebraicGeometry.Flat f := hflat
    exact ⟨e, (inferInstance : AlgebraicGeometry.Flat (f.resLE ⊤ ⊤ e))⟩

end AlgebraicGeometry.Scheme.Hom

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.FunctionField.Normalization

/-!
# Lifting function-field automorphisms to the normalization

Let `X` be an integral scheme and `L` an extension of its function field. A
function-field algebra automorphism of `L` induces a map of `Spec L` over `X`.
The universal property of the normalization then gives an endomorphism of
the normalization of `X` in `L`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.FunctionFieldExtension

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L]
  [Algebra X.functionField L]

/-- The automorphism of `Spec L` induced by an `X.functionField`-algebra automorphism of `L`. -/
noncomputable def galoisSpec (σ : L ≃ₐ[X.functionField] L) :
    Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of L) :=
  Spec.map (CommRingCat.ofHom σ.toRingHom)

/-- An `X.functionField`-algebra automorphism of `L` preserves the canonical morphism to `X`. -/
theorem map_comp_galoisSpec (σ : L ≃ₐ[X.functionField] L) :
    galoisSpec X L σ ≫ map X L = map X L := by
  dsimp [galoisSpec, map, FieldExtension.specMap]
  have h :
      CommRingCat.ofHom (algebraMap X.functionField L) ≫
          CommRingCat.ofHom (↑σ : L →+* L) =
        CommRingCat.ofHom (algebraMap X.functionField L) := by
    apply CommRingCat.hom_ext
    ext x
    exact σ.commutes x
  rw [← Category.assoc, ← Spec.map_comp, h]

/-- The canonical morphism `Spec L ⟶ X` factors through the normalization after applying a
function-field automorphism to `Spec L`. -/
theorem galoisHom_factor (σ : L ≃ₐ[X.functionField] L) :
    map X L =
      (galoisSpec X L σ ≫ (map X L).toNormalization) ≫ (map X L).fromNormalization := by
  simp [Category.assoc, map_comp_galoisSpec]

/-- The automorphism of the normalization induced by an automorphism of its function field. -/
noncomputable def galoisHom (σ : L ≃ₐ[X.functionField] L) :
    (map X L).normalization ⟶ (map X L).normalization :=
  (map X L).normalizationDesc
    (galoisSpec X L σ ≫ (map X L).toNormalization)
    (map X L).fromNormalization
    (galoisHom_factor X L σ)

end AlgebraicGeometry.Scheme.FunctionFieldExtension

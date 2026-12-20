/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Scheme.TwoAffineOpenCover.Restriction
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic

/-!
# Gluing deformation categories along two affine opens

Restriction and global sections give the canonical comparison with the two-fibre
product of coordinate-ring deformation categories.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory AlgebraicGeometry Functor
open scoped AlgebraicGeometry BasedFunctor

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {X : Scheme.{u}} (c : TwoAffineOpenCover X)
variable (hX : X ⟶ Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier))

variable [AlgebraicGeometry.Flat hX]

omit [AlgebraicGeometry.Flat hX] in
private theorem gluing_specStructureHom_w (U : X.Opens) (hU : IsAffineOpen U) :
    hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (hX.sectionsMap U)) = U.ι ≫ hX := by
  change U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (hX.sectionsMap U)) = _
  rw [Scheme.Hom.sectionsMap, CommRingCat.ofHom_hom, Spec.map_comp, ← Category.assoc]
  refine (congrArg
    (fun f => f ≫ Spec.map (Scheme.ΓSpecIso
      (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier)).inv)
    (Scheme.Opens.toSpecΓ_SpecMap_appLE hX ⊤ U le_top)).trans ?_
  simp only [Scheme.Opens.toSpecΓ_top, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  exact Scheme.Hom.resLE_comp_ι hX (U := ⊤) (V := U) le_top

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

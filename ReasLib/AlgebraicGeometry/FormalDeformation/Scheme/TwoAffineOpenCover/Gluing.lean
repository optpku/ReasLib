/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Scheme.TwoAffineOpenCover.Restriction
public import ReasLib.CategoryTheory.Fibered.Fiber.Isomorphism
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Basic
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
  rw [Scheme.Hom.sectionsMap, CommRingCat.ofHom_hom, Spec.map_comp,
    ← Category.assoc, Scheme.Opens.toSpecΓ_SpecMap_appLE, Scheme.Opens.toSpecΓ_top]
  simp only [Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  exact Scheme.Hom.resLE_comp_ι _ _

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

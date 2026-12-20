/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Functor.GroupoidAction.Associated
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import ReasLib.CategoryTheory.Action.OrbitCategory
public import ReasLib.CategoryTheory.CategoryOfElements.Section

/-!
# Objects and arrows of orbit coverings

For a subgroup `H` of the vertex group `End b`, an arrow `f : b ⟶ x` represents a
point over `x` in the category of elements of the associated coset action. The point
is the diagonal orbit of `f` paired with the identity coset.

The arrows between points represented by `f` and `f'` project exactly to the composites
`inv f ≫ h ≫ f'` with `h ∈ H`. In particular, the vertex-group image at the point
represented by the identity arrow at `b` is `H`.
-/

public section

universe u v

namespace CategoryTheory

open QuotientGroup

variable {B : Type u} [Groupoid.{v} B]

/-- An arrow `f : b ⟶ x` represents the object over `x` given by the diagonal orbit of
`(f, [1])` in the category of elements of the associated coset action. -/
abbrev orbitSubgroupCoveringObjOfHom (b : B) (H : Subgroup (End b)) {x : B} (f : b ⟶ x) :
    (associatedAction b (End b ⧸ H)).Elements :=
  (associatedAction b (End b ⧸ H)).elementsMk x
    (Quotient.mk'' (f, ((1 : End b) : End b ⧸ H)))

/-- An element `h ∈ H` determines a morphism from `fH` to `f'H` in the category of
elements of the associated coset action, lying over `inv f ≫ h ≫ f'`. -/
@[expose] noncomputable def orbitSubgroupCoveringHomOfSubgroup (b : B) (H : Subgroup (End b))
    {x x' : B} (f : b ⟶ x) (f' : b ⟶ x') (h : H) :
    orbitSubgroupCoveringObjOfHom b H f ⟶ orbitSubgroupCoveringObjOfHom b H f' :=
  Functor.Elements.homOfMap (orbitSubgroupCoveringObjOfHom b H f)
    (orbitSubgroupCoveringObjOfHom b H f') (inv f ≫ h.1.asHom ≫ f') <| by
    change Quotient.mk'' (f ≫ inv f ≫ h.1.asHom ≫ f', ((1 : End b) : End b ⧸ H)) =
      Quotient.mk'' (f', ((1 : End b) : End b ⧸ H))
    apply _root_.Quotient.sound
    change MulAction.orbitRel (End b) ((b ⟶ x') × (End b ⧸ H))
      (f ≫ inv f ≫ h.1.asHom ≫ f', ((1 : End b) : End b ⧸ H))
      (f', ((1 : End b) : End b ⧸ H))
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_symm]
    refine ⟨h.1, ?_⟩
    apply _root_.Prod.ext
    · change h.1 • (f ≫ inv f ≫ h.1.asHom ≫ f') = f'
      rw [orbitCoveringHomMulAction_smul]
      change Groupoid.inv h.1.asHom ≫ (f ≫ inv f ≫ h.1.asHom ≫ f') = f'
      simp only [Groupoid.inv_eq_inv, IsIso.hom_inv_id_assoc, IsIso.inv_hom_id_assoc]
    · change ((h.1 * 1 : End b) : End b ⧸ H) = ((1 : End b) : End b ⧸ H)
      rw [mul_one, QuotientGroup.eq, mul_one]
      exact H.inv_mem h.2

/-- The canonical projection from `E(G/H)` to `B` sends the morphism determined by `h ∈ H` to the
base-groupoid arrow `f⁻¹ ≫ h ≫ f'`. -/
@[simp] theorem orbitSubgroupCoveringProjection_map_homOfSubgroup (b : B)
    (H : Subgroup (End b)) {x x' : B} (f : b ⟶ x) (f' : b ⟶ x') (h : H) :
    (Functor.Elements.π (associatedAction b (End b ⧸ H))).map
        (orbitSubgroupCoveringHomOfSubgroup b H f f' h) =
      inv f ≫ h.1.asHom ≫ f' :=
  rfl

/-- A base-groupoid arrow `g : x ⟶ x'` occurs as a morphism `fH ⟶ f'H` in `E(G/H)` exactly when
it has the form `f⁻¹ ≫ h ≫ f'` for some `h ∈ H`. -/
theorem exists_orbitSubgroupCoveringHom_iff (b : B) (H : Subgroup (End b))
    {x x' : B} (f : b ⟶ x) (f' : b ⟶ x') (g : x ⟶ x') :
    (∃ α : orbitSubgroupCoveringObjOfHom b H f ⟶ orbitSubgroupCoveringObjOfHom b H f',
      (Functor.Elements.π (associatedAction b (End b ⧸ H))).map α = g) ↔
        ∃ h : H, g = inv f ≫ h.1.asHom ≫ f' := by
  constructor
  · rintro ⟨α, rfl⟩
    have hα := α.map_val
    change Quotient.mk'' (f ≫ α.hom, ((1 : End b) : End b ⧸ H)) =
      Quotient.mk'' (f', ((1 : End b) : End b ⧸ H)) at hα
    rw [_root_.Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_symm] at hα
    rcases hα with ⟨k, hk⟩
    have hk_fst : k • (f ≫ α.hom) = f' := congrArg _root_.Prod.fst hk
    have hk_snd : k • ((1 : End b) : End b ⧸ H) = ((1 : End b) : End b ⧸ H) :=
      congrArg _root_.Prod.snd hk
    have hk_mem : k ∈ H := by
      change ((k * 1 : End b) : End b ⧸ H) = ((1 : End b) : End b ⧸ H) at hk_snd
      rw [mul_one, QuotientGroup.eq, mul_one] at hk_snd
      simpa only [inv_inv] using H.inv_mem hk_snd
    rw [orbitCoveringHomMulAction_smul] at hk_fst
    change Groupoid.inv k.asHom ≫ (f ≫ α.hom) = f' at hk_fst
    refine ⟨⟨k, hk_mem⟩, ?_⟩
    change α.hom = inv f ≫ k.asHom ≫ f'
    simpa only [Groupoid.inv_eq_inv, IsIso.hom_inv_id_assoc, IsIso.inv_hom_id_assoc] using
      (congrArg (fun t : b ⟶ x' => inv f ≫ k.asHom ≫ t) hk_fst)
  · rintro ⟨h, rfl⟩
    exact ⟨orbitSubgroupCoveringHomOfSubgroup b H f f' h,
      orbitSubgroupCoveringProjection_map_homOfSubgroup b H f f' h⟩

/-- A loop `γ` at `b` lies in the image of the vertex group at the identity-coset object
under the associated coset action's elements projection exactly when `γ` belongs to `H`. -/
theorem orbitSubgroupCovering_basepoint_mem_range_iff (b : B) (H : O(End b)) (γ : End b) :
    γ.asHom ∈ ((Functor.Elements.π (associatedAction b (End b ⧸ H))).mapVertexGroup
      (orbitSubgroupCoveringObjOfHom b (H : Subgroup (End b)) (𝟙 b))).range ↔ γ ∈ H := by
  calc
    _ ↔ ∃ α : orbitSubgroupCoveringObjOfHom b (H : Subgroup (End b)) (𝟙 b) ⟶
          orbitSubgroupCoveringObjOfHom b (H : Subgroup (End b)) (𝟙 b),
        (Functor.Elements.π (associatedAction b (End b ⧸ H))).map α = γ.asHom :=
      @MonoidHom.mem_range _ _ _ _
        ((Functor.Elements.π (associatedAction b (End b ⧸ H))).mapVertexGroup
          (orbitSubgroupCoveringObjOfHom b (H : Subgroup (End b)) (𝟙 b))) γ.asHom
    _ ↔ ∃ h : (H : Subgroup (End b)), γ.asHom = inv (𝟙 b) ≫ h.1.asHom ≫ 𝟙 b :=
      exists_orbitSubgroupCoveringHom_iff b (H : Subgroup (End b)) (𝟙 b) (𝟙 b) γ.asHom
    _ ↔ γ ∈ H := by
      constructor
      · rintro ⟨h, hh⟩
        have heq : γ.asHom = h.1.asHom := by simpa using hh
        have heq' : γ = h.1 := congrArg End.of heq
        exact heq'.symm ▸ h.2
      · intro hγ
        exact ⟨⟨γ, hγ⟩, by simp⟩

end CategoryTheory

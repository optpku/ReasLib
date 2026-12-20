/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Opposites
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Category.TopCat.Basic
public import ReasLib.CategoryTheory.Action.OrbitCategory.Hom
import ReasLib.Topology.Algebra.Group.OrbitMap

/-!
# Fixed points as a functor on the orbit category

For a `G`-space `X`, an orbit morphism from `G ⧸ H` to `G ⧸ K` induces
a map from `X^K` to `X^H`. If `α` sends the identity coset to `γK`,
the induced map sends `x` to `γ • x`. This is independent of the choice
of `γ` because `K` fixes `x`.

When each group element acts continuously, these maps are continuous on the
fixed-point subspaces. They respect identities and reverse composition,
giving the functor `fixedPointsFunctor` from the opposite orbit category to `TopCat`.
-/

@[expose] public section

universe u v

open QuotientGroup Topology
open scoped Pointwise

namespace CategoryTheory.OrbitCategory

variable {G : Type u} [Group G] {H K L : O(G)}
variable {X : Type v}

section

variable [MulAction G X]

/-- The canonical fixed coset attached to an orbit-category morphism sends `K`-fixed points of `X`
to `H`-fixed points. -/
-- Proof sketch: if `α : G ⧸ H → G ⧸ K` sends `1H` to `γK`, then `h • γK = γK` for every `h ∈ H`,
-- so `γ⁻¹ h γ ∈ K`. Apply the `K`-fixed condition to `x` and conjugate the action.
theorem fixedPointsMap_mem_fixedPoints (α : H ⟶ K) (x : MulAction.fixedPoints K.toSubgroup X) :
    MulAction.fixedPointsOrbitMap (H := K.toSubgroup) x
      (Subgroup.orbitCategoryHomEvalOne H K α) ∈ MulAction.fixedPoints H.toSubgroup X := by
  -- Choose a representative for the distinguished fixed coset attached to `α`.
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep
    ((Subgroup.orbitCategoryHomEvalOne H K α :
      MulAction.fixedPoints (H : Subgroup G) (G ⧸ K)) : G ⧸ K)
  have hsub := subgroup_map_conj_inv_le_of_quotient_mulActionHom_apply_one α γ hγ.symm
  rw [MulAction.mem_fixedPoints]
  intro h
  rw [Subgroup.pointwise_smul_def] at hsub
  have hk : (γ⁻¹ * (h : G) * γ : G) ∈ K := by
    exact hsub ⟨h, h.2, by simp [mul_assoc]⟩
  have hxk : ((γ⁻¹ * (h : G) * γ : G)) • (x : X) = x := by
    exact (MulAction.mem_fixedPoints.mp x.2) ⟨γ⁻¹ * (h : G) * γ, hk⟩
  -- Rewrite the orbit map through `γ` and then use the `K`-fixed condition on `x`.
  rw [← hγ, MulAction.fixedPointsOrbitMap_apply_mk]
  calc
    (h : G) • (γ • (x : X)) = γ • (((γ⁻¹ * (h : G) * γ : G)) • (x : X)) := by
      simp [smul_smul, mul_assoc]
    _ = γ • (x : X) := by
      simpa using congrArg (fun y : X ↦ γ • y) hxk

/-- The underlying function on fixed-point spaces induced by a morphism in the orbit category. -/
noncomputable def fixedPointsMapFn (α : H ⟶ K) :
    MulAction.fixedPoints K.toSubgroup X → MulAction.fixedPoints H.toSubgroup X :=
  fun x ↦
    ⟨MulAction.fixedPointsOrbitMap (H := K.toSubgroup) x (Subgroup.orbitCategoryHomEvalOne H K α),
      fixedPointsMap_mem_fixedPoints α x⟩

/-- If `α(1H) = γK`, then the induced fixed-point map is translation by
`γ` on underlying points. -/
theorem fixedPointsMapFn_apply_of_apply_one (α : H ⟶ K) {γ : G}
    (hα : α.toFun ((1 : G) : G ⧸ H) = (γ : G ⧸ K)) (x : MulAction.fixedPoints K.toSubgroup X) :
    (fixedPointsMapFn α x : X) = γ • (x : X) := by
  -- Replace the canonical fixed coset `α(1H)` by the representative `γK`.
  change MulAction.fixedPointsOrbitMap (H := K.toSubgroup) x
    (Subgroup.orbitCategoryHomEvalOne H K α) = γ • (x : X)
  change MulAction.fixedPointsOrbitMap (H := K.toSubgroup) x
    (α.toFun ((1 : G) : G ⧸ H)) = γ • (x : X)
  rw [hα, MulAction.fixedPointsOrbitMap_apply_mk]

end

variable [TopologicalSpace X] [MulAction G X]

/-- If every translation on `X` is continuous, the fixed-point map induced by an orbit-category
morphism is continuous. -/
-- On a representative `γK = α(1H)`, evaluation restricts the continuous translation by `γ`.
theorem continuous_fixedPointsMapFn [ContinuousConstSMul G X] (α : H ⟶ K) :
    Continuous (fixedPointsMapFn α :
      MulAction.fixedPoints K.toSubgroup X → MulAction.fixedPoints H.toSubgroup X) :=
  (MulAction.continuous_fixedPointsOrbitMap_eval (H := K.toSubgroup) (X := X)
    (Subgroup.orbitCategoryHomEvalOne H K α)).subtype_mk
      (fixedPointsMap_mem_fixedPoints α)

/-- A morphism in the orbit category induces a continuous map between the corresponding
fixed-point spaces in the contravariant direction. -/
noncomputable def fixedPointsMap [ContinuousConstSMul G X] (α : H ⟶ K) :
    C(MulAction.fixedPoints K.toSubgroup X, MulAction.fixedPoints H.toSubgroup X) :=
  ⟨fixedPointsMapFn α, continuous_fixedPointsMapFn α⟩

/-- The fixed-point map attached to the identity orbit-category morphism is the identity. -/
-- Proof sketch: the identity map sends `1H` to `1H`, so its chosen representative acts by `1`,
-- and the fixed-point map reduces to the identity on `X^H`.
theorem fixedPointsMap_id [ContinuousConstSMul G X] (H : O(G)) :
    fixedPointsMap (𝟙 H) = ContinuousMap.id (MulAction.fixedPoints H.toSubgroup X) := by
  -- Compare the two continuous maps on fixed points and evaluate at the identity coset.
  ext x
  change MulAction.fixedPointsOrbitMap (H := H.toSubgroup) x ((1 : G) : G ⧸ H) = (x : X)
  exact MulAction.fixedPointsOrbitMap_apply_one x

/-- Fixed-point maps compose contravariantly with composition in the orbit category. -/
-- Proof sketch: if `α(1H) = γK` and `β(1K) = δL`, then equivariance gives
-- `(α ≫ β)(1H) = γδL`, so the induced map on fixed points is `x ↦ γ • (δ • x)`.
theorem fixedPointsMap_comp [ContinuousConstSMul G X] (α : H ⟶ K) (β : K ⟶ L) :
    (fixedPointsMap (α ≫ β) :
      C(MulAction.fixedPoints L.toSubgroup X, MulAction.fixedPoints H.toSubgroup X)) =
    (fixedPointsMap α :
      C(MulAction.fixedPoints K.toSubgroup X, MulAction.fixedPoints H.toSubgroup X)).comp
    (fixedPointsMap β :
      C(MulAction.fixedPoints L.toSubgroup X, MulAction.fixedPoints K.toSubgroup X)) := by
  -- Choose representatives for the fixed cosets controlling `α` and `β`.
  obtain ⟨γ, hα_rep⟩ := Quotient.exists_rep
    ((Subgroup.orbitCategoryHomEvalOne H K α :
      MulAction.fixedPoints (H : Subgroup G) (G ⧸ K)) : G ⧸ K)
  obtain ⟨δ, hβ_rep⟩ := Quotient.exists_rep
    ((Subgroup.orbitCategoryHomEvalOne K L β :
      MulAction.fixedPoints (K : Subgroup G) (G ⧸ L)) : G ⧸ L)
  have hα : α.toFun ((1 : G) : G ⧸ H) = (γ : G ⧸ K) := by
    simpa [Subgroup.orbitCategoryHomEvalOne] using hα_rep.symm
  have hβ : β.toFun ((1 : G) : G ⧸ K) = (δ : G ⧸ L) := by
    simpa [Subgroup.orbitCategoryHomEvalOne] using hβ_rep.symm
  have hcomp : (α ≫ β).toFun ((1 : G) : G ⧸ H) = ((γ * δ : G) : G ⧸ L) := by
    -- The composite sends `1H` to `β (γK) = (γδ)L`.
    change β.toFun (Subgroup.orbitCategoryHomEvalOne H K α) = ((γ * δ : G) : G ⧸ L)
    rw [← hα_rep]
    exact quotient_mulActionHom_apply_coe_eq_coe_mul_of_apply_one β δ γ hβ
  -- Compare both continuous maps pointwise, then simplify the action of the product `γ * δ`.
  ext x
  rw [ContinuousMap.comp_apply]
  change (fixedPointsMapFn (α ≫ β) x : X) =
      (fixedPointsMapFn α (fixedPointsMapFn β x) : X)
  rw [fixedPointsMapFn_apply_of_apply_one (α := α ≫ β) hcomp]
  rw [fixedPointsMapFn_apply_of_apply_one (α := α) hα (x := fixedPointsMapFn β x)]
  rw [fixedPointsMapFn_apply_of_apply_one (α := β) hβ]
  simp [smul_smul]

variable (G) (X)

/-- For a group action on a space `X` with continuous translations, the assignment
`G ⧸ H ↦ X^H` defines a contravariant functor from the orbit category to topological spaces. -/
noncomputable def fixedPointsFunctor [ContinuousConstSMul G X] :
    (O(G))ᵒᵖ ⥤ TopCat.{v} where
  obj H := TopCat.of (MulAction.fixedPoints H.unop.toSubgroup X)
  map {_ _} α := TopCat.ofHom (fixedPointsMap α.unop)
  map_id H := by
    simpa using congrArg TopCat.ofHom (fixedPointsMap_id H.unop)
  map_comp α β := by
    simpa using congrArg TopCat.ofHom (fixedPointsMap_comp β.unop α.unop)

/-- The functor `X^{(-)}` sends the orbit `G ⧸ H` to the fixed-point subspace `X^H`. -/
theorem fixedPointsFunctor_obj [ContinuousConstSMul G X] (H : (O(G))ᵒᵖ) :
    (fixedPointsFunctor G X).obj H = TopCat.of (MulAction.fixedPoints H.unop.toSubgroup X) :=
  rfl

end CategoryTheory.OrbitCategory

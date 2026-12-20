/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron.VertexRayDual
public import ReasLib.Analysis.Convex.MatrixPolyhedron.FacetCharacterization
import ReasLib.LinearAlgebra.Matrix.Kernel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Facets in the vertex and ray representation

For a full-dimensional pointed polyhedron given by its vertices and representatives
of its extreme recession rays, a valid inequality defines a facet exactly when
its coefficient pair generates an extreme ray of the cone of valid inequalities
and is tight at a listed vertex. Points of the equality face admit lifted
representations in which positive vertex weights occur only at tight vertices
and positive ray weights occur only on rays with zero slope.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Section 3.18.
-/

public section

open scoped BigOperators Matrix Pointwise

namespace MatrixPolyhedron

open Module

/-- A listed vertex that is tight for `(α, β)` lies in the equality
face `face_set P α β`. -/
private lemma mem_faceSet_of_tightVertex
    {n p : ℕ}
    {P : Set (Fin n → ℝ)}
    {V : Matrix (Fin n) (Fin p) ℝ}
    (hvertices : Set.range Vᵀ = P.extremePoints ℝ)
    {α : Fin n → ℝ}
    {β : ℝ}
    {i : Fin p}
    (hi : (α ᵥ* V) i = β) :
    Vᵀ i ∈ face_set P α β := by
  -- Membership in the equality face is exactly ambient feasibility plus tightness of the row.
  have hvertex_mem : Vᵀ i ∈ P := by
    have hvertex_extreme : Vᵀ i ∈ P.extremePoints ℝ := by
      rw [← hvertices]
      exact Set.mem_range_self i
    exact extremePoints_subset hvertex_extreme
  refine (mem_face_set_iff).2 ⟨hvertex_mem, ?_⟩
  -- Rewrite the tight lifted-row identity back to the source dot-product spelling.
  simpa [Matrix.vecMul, dotProduct] using hi

/-- If some listed vertex is tight for `(α, β)`, then the equality face
`face_set P α β` is nonempty. -/
private lemma faceSet_nonempty_of_exists_tightVertex
    {n p : ℕ}
    {P : Set (Fin n → ℝ)}
    {V : Matrix (Fin n) (Fin p) ℝ}
    (hvertices : Set.range Vᵀ = P.extremePoints ℝ)
    {α : Fin n → ℝ}
    {β : ℝ}
    (htight : ∃ i : Fin p, (α ᵥ* V) i = β) :
    (face_set P α β).Nonempty := by
  rcases htight with ⟨i, hi⟩
  -- The tight listed vertex itself is the required face point.
  exact ⟨Vᵀ i, mem_faceSet_of_tightVertex hvertices hi⟩

/-- A point on the equality face admits lifted coefficients whose
positive support is concentrated on tight listed vertices and tight listed rays. -/
lemma exists_vertexRayWeights_tight_of_mem_faceSet
    {n p q : ℕ}
    {P : Set (Fin n → ℝ)}
    (V : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin q) ℝ)
    (hpolyhedron : is_polyhedron P)
    (hfull : affineSpan ℝ P = ⊤)
    (hpointed : is_pointed ℝ P)
    (hvertices : Set.range Vᵀ = P.extremePoints ℝ)
    (hrays : ∀ j : Fin q, IsExtremeRayOfPointedPolyhedron P (Rᵀ j))
    (h_extreme_rep :
      ∀ r : Fin n → ℝ, IsExtremeRayOfPointedPolyhedron P r →
        ∃ j : Fin q, SameRay ℝ r (Rᵀ j))
    {α : Fin n → ℝ}
    {β : ℝ}
    {x : Fin n → ℝ}
    (hx : x ∈ face_set P α β)
    (hdual : (α, β) ∈ vertexRayDualCone V R) :
    ∃ lam : Fin p → ℝ, ∃ mu : Fin q → ℝ,
      VertexRayLiftedFeasible V R (x, lam, mu) ∧
        (∀ i : Fin p, 0 < lam i → (α ᵥ* V) i = β) ∧
        (∀ j : Fin q, 0 < mu j → (α ᵥ* R) j = 0) := by
  have hxP : x ∈ P := (mem_face_set_iff.mp hx).1
  have hx_tight : α ⬝ᵥ x = β := (mem_face_set_iff.mp hx).2
  rcases exists_vertexRayLiftedFeasible_of_mem
      P V R hpolyhedron hpointed hvertices hrays h_extreme_rep hxP with
    ⟨lam, mu, hfeas⟩
  refine ⟨lam, mu, hfeas, ?_, ?_⟩
  · intro i hi_pos
    -- Normalize the lifted feasibility witness before analyzing the slack sums.
    have hx_repr : x = V *ᵥ lam + R *ᵥ mu := VertexRayLiftedFeasible.eq_repr hfeas
    have hvertex_le : α ⬝ᵥ (V *ᵥ lam) ≤ β := by
      calc
        α ⬝ᵥ (V *ᵥ lam) = (α ᵥ* V) ⬝ᵥ lam := by
          rw [Matrix.dotProduct_mulVec]
        _ = ∑ k, (α ᵥ* V) k * lam k := by
          simp [dotProduct]
        _ ≤ ∑ k, β * lam k := by
          refine Finset.sum_le_sum ?_
          intro k hk
          simpa [mul_comm] using
            mul_le_mul_of_nonneg_left (hdual.1 k) (hfeas.lambda_nonneg k)
        _ = β * ∑ k, lam k := by
          rw [Finset.mul_sum]
        _ = β := by
          rw [hfeas.lambda_sum_one, mul_one]
    have hray_le : α ⬝ᵥ (R *ᵥ mu) ≤ 0 := by
      calc
        α ⬝ᵥ (R *ᵥ mu) = (α ᵥ* R) ⬝ᵥ mu := by
          rw [Matrix.dotProduct_mulVec]
        _ = ∑ j, (α ᵥ* R) j * mu j := by
          simp [dotProduct]
        _ ≤ ∑ j, 0 * mu j := by
          refine Finset.sum_le_sum ?_
          intro j hj
          exact mul_le_mul_of_nonneg_right (hdual.2 j) (hfeas.mu_nonneg j)
        _ = 0 := by simp
    have hx_split :
        α ⬝ᵥ x = α ⬝ᵥ (V *ᵥ lam) + α ⬝ᵥ (R *ᵥ mu) := by
      rw [hx_repr]
      simp [dotProduct_add]
    -- The ray contribution is nonpositive, so tightness of `x` forces the vertex average to
    -- achieve the upper bound `β`.
    have hvertex_eq : α ⬝ᵥ (V *ᵥ lam) = β := by
      linarith
    have hslack_sum :
        ∑ k, lam k * (β - (α ᵥ* V) k) = 0 := by
      calc
        ∑ k, lam k * (β - (α ᵥ* V) k)
            = ∑ k, (lam k * β - lam k * ((α ᵥ* V) k)) := by
                refine Finset.sum_congr rfl ?_
                intro k hk
                ring
        _ = (∑ k, lam k * β) - ∑ k, lam k * ((α ᵥ* V) k) := by
              rw [Finset.sum_sub_distrib]
        _ = (∑ k, lam k) * β - ∑ k, ((α ᵥ* V) k * lam k) := by
              congr 1
              · rw [Finset.sum_mul]
              · refine Finset.sum_congr rfl ?_
                intro k hk
                ring
        _ = β * ∑ k, lam k - ∑ k, ((α ᵥ* V) k * lam k) := by
              ring
        _ = β - α ⬝ᵥ (V *ᵥ lam) := by
              rw [hfeas.lambda_sum_one, mul_one, Matrix.dotProduct_mulVec]
              simp [dotProduct]
        _ = 0 := by rw [hvertex_eq, sub_self]
    have hterm_zero :
        ∀ k : Fin p, lam k * (β - (α ᵥ* V) k) = 0 := by
      have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin p)), 0 ≤ lam k * (β - (α ᵥ* V) k) := by
        intro k hk
        exact mul_nonneg (hfeas.lambda_nonneg k) (sub_nonneg.mpr (hdual.1 k))
      simpa using (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hslack_sum
    have hgap_zero : β - (α ᵥ* V) i = 0 := by
      rcases mul_eq_zero.mp (hterm_zero i) with hlam_zero | hgap_zero
      · exact False.elim ((ne_of_gt hi_pos) hlam_zero)
      · exact hgap_zero
    linarith
  · intro j hj_pos
    -- Reuse the same canonical representation for the ray-support argument.
    have hx_repr : x = V *ᵥ lam + R *ᵥ mu := VertexRayLiftedFeasible.eq_repr hfeas
    have hvertex_le : α ⬝ᵥ (V *ᵥ lam) ≤ β := by
      calc
        α ⬝ᵥ (V *ᵥ lam) = (α ᵥ* V) ⬝ᵥ lam := by
          rw [Matrix.dotProduct_mulVec]
        _ = ∑ k, (α ᵥ* V) k * lam k := by
          simp [dotProduct]
        _ ≤ ∑ k, β * lam k := by
          refine Finset.sum_le_sum ?_
          intro k hk
          simpa [mul_comm] using
            mul_le_mul_of_nonneg_left (hdual.1 k) (hfeas.lambda_nonneg k)
        _ = β * ∑ k, lam k := by
          rw [Finset.mul_sum]
        _ = β := by
          rw [hfeas.lambda_sum_one, mul_one]
    have hray_le : α ⬝ᵥ (R *ᵥ mu) ≤ 0 := by
      calc
        α ⬝ᵥ (R *ᵥ mu) = (α ᵥ* R) ⬝ᵥ mu := by
          rw [Matrix.dotProduct_mulVec]
        _ = ∑ k, (α ᵥ* R) k * mu k := by
          simp [dotProduct]
        _ ≤ ∑ k, 0 * mu k := by
          refine Finset.sum_le_sum ?_
          intro k hk
          exact mul_le_mul_of_nonneg_right (hdual.2 k) (hfeas.mu_nonneg k)
        _ = 0 := by simp
    have hx_split :
        α ⬝ᵥ x = α ⬝ᵥ (V *ᵥ lam) + α ⬝ᵥ (R *ᵥ mu) := by
      rw [hx_repr]
      simp [dotProduct_add]
    have hray_eq_zero : α ⬝ᵥ (R *ᵥ mu) = 0 := by
      linarith
    have hslack_sum :
        ∑ k, mu k * (-(α ᵥ* R) k) = 0 := by
      calc
        ∑ k, mu k * (-(α ᵥ* R) k)
            = ∑ k, -((α ᵥ* R) k * mu k) := by
                refine Finset.sum_congr rfl ?_
                intro k hk
                ring
        _ = -∑ k, ((α ᵥ* R) k * mu k) := by
              rw [Finset.sum_neg_distrib]
        _ = -(α ⬝ᵥ (R *ᵥ mu)) := by
              rw [Matrix.dotProduct_mulVec]
              simp [dotProduct]
        _ = 0 := by rw [hray_eq_zero, neg_zero]
    have hterm_zero :
        ∀ k : Fin q, mu k * (-(α ᵥ* R) k) = 0 := by
      have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin q)), 0 ≤ mu k * (-(α ᵥ* R) k) := by
        intro k hk
        exact mul_nonneg (hfeas.mu_nonneg k) (neg_nonneg.mpr (hdual.2 k))
      simpa using (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hslack_sum
    have hgap_zero : -(α ᵥ* R) j = 0 := by
      rcases mul_eq_zero.mp (hterm_zero j) with hmu_zero | hgap_zero
      · exact False.elim ((ne_of_gt hj_pos) hmu_zero)
      · exact hgap_zero
    linarith

/-- Every nonempty equality face of a dual-cone inequality contains a
tight listed vertex. -/
private lemma exists_tightVertex_of_faceSet_point
    {n p q : ℕ}
    {P : Set (Fin n → ℝ)}
    (V : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin q) ℝ)
    (hpolyhedron : is_polyhedron P)
    (hfull : affineSpan ℝ P = ⊤)
    (hpointed : is_pointed ℝ P)
    (hvertices : Set.range Vᵀ = P.extremePoints ℝ)
    (hrays : ∀ j : Fin q, IsExtremeRayOfPointedPolyhedron P (Rᵀ j))
    (h_extreme_rep :
      ∀ r : Fin n → ℝ, IsExtremeRayOfPointedPolyhedron P r →
        ∃ j : Fin q, SameRay ℝ r (Rᵀ j))
    {α : Fin n → ℝ}
    {β : ℝ}
    {x : Fin n → ℝ}
    (hx : x ∈ face_set P α β)
    (hdual : (α, β) ∈ vertexRayDualCone V R) :
    ∃ i : Fin p, (α ᵥ* V) i = β := by
  rcases exists_vertexRayWeights_tight_of_mem_faceSet
      V R hpolyhedron hfull hpointed hvertices hrays h_extreme_rep hx hdual with
    ⟨lam, mu, hfeas, hlam_tight, _⟩
  by_contra htight
  -- If no listed vertex were tight, every barycentric weight would have to vanish, contradicting
  -- `∑ λ = 1`.
  have hnot_pos : ∀ i : Fin p, ¬ 0 < lam i := by
    intro i hi
    exact htight ⟨i, hlam_tight i hi⟩
  have hlam_zero : ∀ i : Fin p, lam i = 0 := by
    intro i
    exact le_antisymm (le_of_not_gt (hnot_pos i)) (hfeas.lambda_nonneg i)
  have : (1 : ℝ) = 0 := by
    calc
      (1 : ℝ) = ∑ i, lam i := by symm; exact hfeas.lambda_sum_one
      _ = 0 := by simp [hlam_zero]
  exact one_ne_zero this

/-- Tightness of a summed valid inequality forces tightness of each
valid summand. -/
private lemma sum_tight_implies_component_tight
    {n : ℕ}
    {P : Set (Fin n → ℝ)}
    {α₁ α₂ x : Fin n → ℝ}
    {β₁ β₂ : ℝ}
    (hvalid₁ : is_valid_inequality P α₁ β₁)
    (hvalid₂ : is_valid_inequality P α₂ β₂)
    (hx : x ∈ face_set P (α₁ + α₂) (β₁ + β₂)) :
    x ∈ face_set P α₁ β₁ ∧ x ∈ face_set P α₂ β₂ := by
  have hxP : x ∈ P := (mem_face_set_iff.mp hx).1
  have hx_sum : (α₁ + α₂) ⬝ᵥ x = β₁ + β₂ := (mem_face_set_iff.mp hx).2
  have hle₁ : α₁ ⬝ᵥ x ≤ β₁ := (is_valid_inequality_iff.mp hvalid₁) hxP
  have hle₂ : α₂ ⬝ᵥ x ≤ β₂ := (is_valid_inequality_iff.mp hvalid₂) hxP
  have hx_sum' : α₁ ⬝ᵥ x + α₂ ⬝ᵥ x = β₁ + β₂ := by
    simpa [dotProduct_add] using hx_sum
  have heq₁ : α₁ ⬝ᵥ x = β₁ := by
    linarith
  have heq₂ : α₂ ⬝ᵥ x = β₂ := by
    linarith
  exact ⟨(mem_face_set_iff).2 ⟨hxP, heq₁⟩, (mem_face_set_iff).2 ⟨hxP, heq₂⟩⟩

/-- An equality holding throughout a set with full affine span has zero coefficient pair. -/
private lemma pair_eq_zero_of_faceSet_eq_self
    {n : ℕ}
    {P : Set (Fin n → ℝ)}
    {c : Fin n → ℝ}
    {δ : ℝ}
    (hfull : affineSpan ℝ P = ⊤)
    (hface_all : face_set P c δ = P) :
    (c, δ) = 0 := by
  have hsubset : P ⊆ {x : Fin n → ℝ | c ⬝ᵥ x = δ} := by
    intro x hx
    have hx_face : x ∈ face_set P c δ := by
      simpa [hface_all] using hx
    exact (mem_face_set_iff.mp hx_face).2
  have hspan_subset :
      (affineSpan ℝ P : Set (Fin n → ℝ)) ⊆ {x : Fin n → ℝ | c ⬝ᵥ x = δ} :=
    affineSpan_subset_hyperplane_of_subset hsubset
  have hall : ∀ x : Fin n → ℝ, c ⬝ᵥ x = δ := by
    intro x
    have hx_aff : x ∈ affineSpan ℝ P := by
      rw [hfull]
      simp
    exact hspan_subset hx_aff
  have hδ : δ = 0 := by
    simpa using (hall 0).symm
  have hc : c = 0 := by
    ext i
    have hi := hall (Pi.single i 1)
    simpa [hδ, dotProduct, Pi.single_apply] using hi
  ext <;> simp [hc, hδ]

/-- A nonempty finite index type `Fin n` satisfies `(n - 1) + 1 = n`.
-/
private lemma fin_sub_one_add_one_eq
    {n : ℕ}
    (k : Fin n) :
    (n - 1) + 1 = n := by
  have hn_pos : 0 < n := Fin.pos_iff_nonempty.mpr ⟨k⟩
  exact Nat.sub_add_cancel (Nat.succ_le_of_lt hn_pos)

/-- A nonzero vector in `ℝ^n` forces `n` to be positive. -/
private lemma fin_dim_pos_of_ne_zero_vector
    {n : ℕ}
    {v : Fin n → ℝ}
    (hv : v ≠ 0) :
    0 < n := by
  by_cases hzero : n = 0
  · subst hzero
    exfalso
    apply hv
    ext i
    exact Fin.elim0 i
  · exact Nat.pos_of_ne_zero hzero

/-- A nonzero valid inequality with a nonempty equality face cuts out a
proper face on any full-dimensional polyhedron. -/
private lemma proper_face_of_valid_nonzero_of_full_span
    {n : ℕ}
    {P : Set (Fin n → ℝ)}
    {c : Fin n → ℝ}
    {δ : ℝ}
    (hvalid : is_valid_inequality P c δ)
    (hfull : affineSpan ℝ P = ⊤)
    (hpair_ne : (c, δ) ≠ 0)
    (hface_nonempty : (face_set P c δ).Nonempty) :
    is_proper_face P (face_set P c δ) := by
  have hface_ne : face_set P c δ ≠ P := by
    intro hface_all
    exact hpair_ne (pair_eq_zero_of_faceSet_eq_self hfull hface_all)
  have hface_ssubset : face_set P c δ ⊂ P := by
    refine ⟨?_, ?_⟩
    intro x hx
    exact (mem_face_set_iff.mp hx).1
    intro hP_subset
    exact hface_ne (Set.Subset.antisymm (fun x hx ↦ (mem_face_set_iff.mp hx).1) hP_subset)
  -- A nontrivial equality face of a valid inequality is a proper face by definition.
  exact
    (is_proper_face_iff).2
      ⟨isExposed_face_set_of_valid_inequality hvalid, hface_nonempty, hface_ssubset⟩

/-- A tight lifted vertex row is in the span of the selected independent active rows
when the signed coefficient pair is nonzero. -/
private lemma tight_vertex_row_mem_span_selected_rows_of_zero_slope
    {n p q : ℕ}
    (V : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin q) ℝ)
    {α : Fin n → ℝ}
    {β : ℝ}
    {I : Fin n ↪ Fin (p + q)}
    (hI_active :
      ∀ k : Fin n,
        ((lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose *ᵥ Fin.snoc α (-β)) (I k) = 0)
    (hI_linearIndependent :
      LinearIndependent ℝ
        (fun k : Fin n ↦ (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (I k)))
    (hαβ_ne : (α, β) ≠ 0)
    {i : Fin p}
    (hi : (α ᵥ* V) i = β) :
    ((lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (finSumFinEquiv (Sum.inl i))) ∈
      Submodule.span ℝ
        (Set.range fun k : Fin n ↦ (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (I k)) := by
  let A : Matrix (Fin (p + q)) (Fin (n + 1)) ℝ := (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose
  let rbar : Fin (n + 1) → ℝ := Fin.snoc α (-β)
  have hrbar_ne : rbar ≠ 0 := by
    intro hrbar_zero
    apply hαβ_ne
    apply (signedPairLiftedLinearEquiv n).injective
    rw [map_zero]
    simpa only [signedPairLiftedLinearEquiv_apply] using hrbar_zero
  have hi_active : (A *ᵥ rbar) (finSumFinEquiv (Sum.inl i)) = 0 := by
    -- Convert tightness of the listed vertex into an active row of the lifted system.
    simpa [A, rbar] using (liftedVertexRay_vertexRow_active_iff V R α β i).2 hi
  exact Matrix.row_mem_span_of_selected_rows_annihilate A hrbar_ne I hI_active
    hI_linearIndependent hi_active

/-- If all selected active rows are lifted ray rows, then every vector in
their span has last coordinate `0`. -/
private lemma last_coordinate_zero_on_span_of_selected_ray_rows
    {n p q : ℕ}
    (V : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin q) ℝ)
    {I : Fin n ↪ Fin (p + q)}
    (hI_is_ray : ∀ k : Fin n, ∃ j : Fin q, I k = finSumFinEquiv (Sum.inr j))
    {x : Fin (n + 1) → ℝ}
    (hx :
      x ∈ Submodule.span ℝ
        (Set.range fun k : Fin n ↦ (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (I k))) :
    x (Fin.last n) = 0 := by
  let evalLast : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ y (Fin.last n)
      map_add' := by
        intro y z
        simp
      map_smul' := by
        intro a y
        simp }
  have hspan_le : Submodule.span ℝ
      (Set.range fun k : Fin n ↦ (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (I k)) ≤
        LinearMap.ker evalLast := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    rcases hI_is_ray k with ⟨j, hj⟩
    refine LinearMap.mem_ker.2 ?_
    -- Every selected ray row has last coordinate `0`, so the whole span stays in that kernel.
    simpa [evalLast, hj] using liftedVertexRay_rayRow_last V R j
  exact LinearMap.mem_ker.mp (hspan_le hx)

/-- Among `n` selected active independent lifted rows at
`Fin.snoc α (-β)`, at least one row must be a lifted vertex row when some listed vertex is tight.
-/
private lemma selected_active_rows_contain_vertex_anchor
    {n p q : ℕ}
    (V : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin q) ℝ)
    {α : Fin n → ℝ}
    {β : ℝ}
    {I : Fin n ↪ Fin (p + q)}
    (hI_active :
      ∀ k : Fin n,
        ((lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose *ᵥ Fin.snoc α (-β)) (I k) = 0)
    (hI_linearIndependent :
      LinearIndependent ℝ
        (fun k : Fin n ↦ (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (I k)))
    (hαβ_ne : (α, β) ≠ 0)
    (htight : ∃ i : Fin p, (α ᵥ* V) i = β) :
    ∃ k0 : Fin n, ∃ i0 : Fin p, I k0 = finSumFinEquiv (Sum.inl i0) := by
  by_contra hno_vertex
  have hI_is_ray : ∀ k : Fin n, ∃ j : Fin q, I k = finSumFinEquiv (Sum.inr j) := by
    intro k
    -- If a selected row were a vertex row, it would contradict the no-anchor assumption.
    cases hsplit : finSumFinEquiv.symm (I k) with
    | inl i =>
        have hk : I k = finSumFinEquiv (Sum.inl i) := by
          simpa using congrArg finSumFinEquiv hsplit
        exact False.elim (hno_vertex ⟨k, i, hk⟩)
    | inr j =>
        exact ⟨j, by simpa using congrArg finSumFinEquiv hsplit⟩
  rcases htight with ⟨i, hi⟩
  have hrow_mem :
      ((lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (finSumFinEquiv (Sum.inl i))) ∈
        Submodule.span ℝ
          (Set.range fun k : Fin n ↦ (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (I k)) :=
    tight_vertex_row_mem_span_selected_rows_of_zero_slope
      V R hI_active hI_linearIndependent hαβ_ne hi
  have hlast_zero :
      ((lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (finSumFinEquiv (Sum.inl i))) (Fin.last n) = 0 :=
    last_coordinate_zero_on_span_of_selected_ray_rows V R hI_is_ray hrow_mem
  have hlast_one :
      ((lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (finSumFinEquiv (Sum.inl i))) (Fin.last n) = 1 :=
    liftedVertexRay_vertexRow_last V R i
  linarith

/-- The canonical `succAbove` complement skips the anchored row `k0`. -/
private lemma anchored_skip_ne_anchor_succAbove
    {n : ℕ}
    {k0 : Fin n}
    (t : Fin (n - 1)) :
    let hn_cast : (n - 1) + 1 = n := fin_sub_one_add_one_eq k0
    let pivot : Fin ((n - 1) + 1) := Fin.cast hn_cast.symm k0
    let skip : Fin (n - 1) → Fin n := fun s ↦ Fin.cast hn_cast (pivot.succAboveEmb s)
    skip t ≠ k0 := by
  dsimp
  have hn_cast : (n - 1) + 1 = n := fin_sub_one_add_one_eq k0
  let pivot : Fin ((n - 1) + 1) := Fin.cast hn_cast.symm k0
  let skip : Fin (n - 1) → Fin n := fun s ↦ Fin.cast hn_cast (pivot.succAboveEmb s)
  intro hskip
  have hpivot :
      pivot.succAboveEmb t = pivot := by
    apply Fin.cast_injective hn_cast
    simpa [skip, pivot] using hskip
  exact Fin.succAbove_ne pivot t hpivot

/-- After anchoring at the selected vertex row `k0`, every remaining
selected lifted row has last coordinate `0`; deleting the last coordinate is therefore reversed by
`Fin.snoc · 0`. -/
private lemma anchored_selected_row_eq_snoc_projection_succAbove
    {n p q : ℕ}
    (V : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin q) ℝ)
    {I : Fin n ↪ Fin (p + q)}
    {k0 : Fin n}
    {i0 : Fin p}
    (hk0 : I k0 = finSumFinEquiv (Sum.inl i0))
    (t : Fin (n - 1)) :
    let hn_cast : (n - 1) + 1 = n := fin_sub_one_add_one_eq k0
    let pivot : Fin ((n - 1) + 1) := Fin.cast hn_cast.symm k0
    let skip : Fin (n - 1) → Fin n := fun s ↦ Fin.cast hn_cast (pivot.succAboveEmb s)
    let u : Fin n → Fin (n + 1) → ℝ :=
      fun k ↦ (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (I k)
    let z : Fin (n - 1) → Fin (n + 1) → ℝ :=
      fun s ↦ u (skip s) - (u (skip s)) (Fin.last n) • u k0
    let w : Fin (n - 1) → Fin n → ℝ :=
      fun s i ↦ z s i.castSucc
    z t (Fin.last n) = 0 ∧ Fin.snoc (w t) 0 = z t := by
  have hn_cast : (n - 1) + 1 = n := fin_sub_one_add_one_eq k0
  let pivot : Fin ((n - 1) + 1) := Fin.cast hn_cast.symm k0
  let skip : Fin (n - 1) → Fin n := fun s ↦ Fin.cast hn_cast (pivot.succAboveEmb s)
  let u : Fin n → Fin (n + 1) → ℝ := fun k ↦ (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (I k)
  let z : Fin (n - 1) → Fin (n + 1) → ℝ :=
    fun s ↦ u (skip s) - (u (skip s)) (Fin.last n) • u k0
  let w : Fin (n - 1) → Fin n → ℝ := fun s i ↦ z s i.castSucc
  have hk0_last : u k0 (Fin.last n) = 1 := by
    -- The anchor row is a lifted vertex row, so its homogenizing coordinate is `1`.
    simpa [u, hk0] using liftedVertexRay_vertexRow_last V R i0
  have hz_last : z t (Fin.last n) = 0 := by
    cases hsplit : finSumFinEquiv.symm (I (skip t)) with
    | inl i =>
        have hrow :
            u (skip t) (Fin.last n) = 1 := by
          have hIt : I (skip t) = finSumFinEquiv (Sum.inl i) := by
            simpa using congrArg finSumFinEquiv hsplit
          simpa [u, hIt] using liftedVertexRay_vertexRow_last V R i
        simp [z, hrow, hk0_last]
    | inr j =>
        have hrow :
            u (skip t) (Fin.last n) = 0 := by
          have hIt : I (skip t) = finSumFinEquiv (Sum.inr j) := by
            simpa using congrArg finSumFinEquiv hsplit
          simpa [u, hIt] using liftedVertexRay_rayRow_last V R j
        simp [z, hrow, hk0_last]
  refine ⟨hz_last, ?_⟩
  ext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · simp
  · change (Fin.snoc (w t) 0 : Fin (n + 1) → ℝ) (Fin.last n) = z t (Fin.last n)
    rw [Fin.snoc_last, hz_last]

/-- Inserting the compensating anchor coefficient at `pivot` rewrites a
linear combination of anchored differences back as a linear combination of the full family. -/
private lemma insertNth_sum_smul_eq_sum_anchored_differences
    {m : ℕ}
    {E : Type*}
    [AddCommGroup E] [Module ℝ E]
    (pivot : Fin (m + 1))
    (u : Fin (m + 1) → E)
    (a c : Fin m → ℝ) :
    let d : Fin (m + 1) → ℝ := Fin.insertNth pivot (-∑ t, c t * a t) c
    ∑ k : Fin (m + 1), d k • u k =
      ∑ t : Fin m, c t • (u (pivot.succAbove t) - a t • u pivot) := by
  let d : Fin (m + 1) → ℝ := Fin.insertNth pivot (-∑ t, c t * a t) c
  change ∑ k : Fin (m + 1), d k • u k =
      ∑ t : Fin m, c t • (u (pivot.succAbove t) - a t • u pivot)
  -- Split the full sum at the anchored index, then absorb the anchor coefficient into the
  -- anchored-difference summands.
  calc
    ∑ k : Fin (m + 1), d k • u k
        = (-∑ t : Fin m, c t * a t) • u pivot + ∑ t : Fin m, c t • u (pivot.succAbove t) := by
            simpa [d] using
              (Fin.sum_univ_succAbove
                (f := fun k : Fin (m + 1) ↦ d k • u k)
                pivot)
    _
        = (∑ t : Fin m, (-(c t * a t)) • u pivot) + ∑ t : Fin m, c t • u (pivot.succAbove t) := by
            congr 1
            rw [show (-∑ t : Fin m, c t * a t) = ∑ t : Fin m, -(c t * a t) by
              simp [Finset.sum_neg_distrib], Finset.sum_smul]
    _ = ∑ t : Fin m, ((-(c t * a t)) • u pivot + c t • u (pivot.succAbove t)) := by
          rw [← Finset.sum_add_distrib]
    _ = ∑ t : Fin m, c t • (u (pivot.succAbove t) - a t • u pivot) := by
          refine Finset.sum_congr rfl ?_
          intro t ht
          rw [sub_eq_add_neg, smul_add, smul_neg, smul_smul]
          simp [mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc]

/-- After anchoring the selected lifted rows at a selected vertex row,
deleting the last coordinate along the canonical `succAbove` complement preserves linear
independence. -/
private lemma anchored_rows_linearIndependent_after_projection
    {n p q : ℕ}
    (V : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin q) ℝ)
    {I : Fin n ↪ Fin (p + q)}
    {k0 : Fin n}
    {i0 : Fin p}
    (hk0 : I k0 = finSumFinEquiv (Sum.inl i0))
    (hI_linearIndependent :
      LinearIndependent ℝ
        (fun k : Fin n ↦ (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (I k))) :
    let hn_cast : (n - 1) + 1 = n := fin_sub_one_add_one_eq k0
    let pivot : Fin ((n - 1) + 1) := Fin.cast hn_cast.symm k0
    let skip : Fin (n - 1) → Fin n := fun t ↦ Fin.cast hn_cast (pivot.succAboveEmb t)
    let u : Fin n → Fin (n + 1) → ℝ :=
      fun k ↦ (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (I k)
    let z : Fin (n - 1) → Fin (n + 1) → ℝ :=
      fun t ↦ u (skip t) - (u (skip t)) (Fin.last n) • u k0
    let w : Fin (n - 1) → Fin n → ℝ :=
      fun t i ↦ z t i.castSucc
    LinearIndependent ℝ w := by
  have hn_cast : (n - 1) + 1 = n := fin_sub_one_add_one_eq k0
  let pivot : Fin ((n - 1) + 1) := Fin.cast hn_cast.symm k0
  let skip : Fin (n - 1) → Fin n := fun t ↦ Fin.cast hn_cast (pivot.succAboveEmb t)
  let u : Fin n → Fin (n + 1) → ℝ := fun k ↦ (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (I k)
  let u' : Fin ((n - 1) + 1) → Fin (n + 1) → ℝ := fun k ↦ u (Fin.cast hn_cast k)
  let z : Fin (n - 1) → Fin (n + 1) → ℝ :=
    fun t ↦ u (skip t) - (u (skip t)) (Fin.last n) • u k0
  let w : Fin (n - 1) → Fin n → ℝ := fun t i ↦ z t i.castSucc
  have hu' : LinearIndependent ℝ u' := by
    -- Reindex the selected lifted rows along the canonical cast `Fin ((n - 1) + 1) ≃ Fin n`.
    exact hI_linearIndependent.comp (Fin.cast hn_cast) (Fin.cast_injective hn_cast)
  rw [Fintype.linearIndependent_iff]
  intro f hfg t
  have hsnoc :
      ∑ s : Fin (n - 1), f s • Fin.snoc (w s) 0 = 0 := by
    -- Compare the lifted sums coordinatewise: the cast-succ coordinates come from `hfg`, and the
    -- last coordinate is zero on both sides.
    ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · have hij := congrArg (fun y : Fin n → ℝ ↦ y j) hfg
      change (∑ s : Fin (n - 1), f s • Fin.snoc (w s) (0 : ℝ)) j.castSucc = 0
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Fin.snoc_castSucc] using hij
    · simp
  have hz :
      ∑ s : Fin (n - 1), f s • z s = 0 := by
    -- Replace each lifted `Fin.snoc (w s) 0` with the anchored row `z s`.
    have hsum_eq :
        ∑ s : Fin (n - 1), f s • z s =
          ∑ s : Fin (n - 1), f s • Fin.snoc (w s) 0 := by
      refine Finset.sum_congr rfl ?_
      intro s hs
      rcases anchored_selected_row_eq_snoc_projection_succAbove V R hk0 s with ⟨_, hsz⟩
      rw [hsz]
    rw [hsum_eq]
    exact hsnoc
  let af : Fin (n - 1) → ℝ := fun s ↦ (u' (pivot.succAbove s)) (Fin.last n)
  let df : Fin ((n - 1) + 1) → ℝ := Fin.insertNth pivot (-∑ s, f s * af s) f
  have hfull :
      ∑ k : Fin ((n - 1) + 1), df k • u' k = 0 := by
    calc
      ∑ k : Fin ((n - 1) + 1), df k • u' k
          = ∑ s : Fin (n - 1), f s • (u' (pivot.succAbove s) - af s • u' pivot) := by
              simpa [df, af, u', z, skip, pivot, hn_cast, Fin.cast_eq_self] using
                insertNth_sum_smul_eq_sum_anchored_differences pivot u' af f
      _ = 0 := by
            simpa [af, u', z, skip, pivot, hn_cast, Fin.cast_eq_self] using hz
  have hcoeff := (Fintype.linearIndependent_iff.mp hu' df hfull) (pivot.succAbove t)
  simpa [df] using hcoeff

/-- A recession direction with zero slope at a point of the equality
face lies in the direction space of that face. -/
private lemma recession_direction_mem_faceSet_direction
    {n : ℕ}
    {P : Set (Fin n → ℝ)}
    {α x0 r : Fin n → ℝ}
    {β : ℝ}
    (hx0 : x0 ∈ face_set P α β)
    (hr : r ∈ recessionCone ℝ P)
    (hzero : α ⬝ᵥ r = 0) :
    r ∈ (affineSpan ℝ (face_set P α β)).direction := by
  have hx0P : x0 ∈ P := (mem_face_set_iff.mp hx0).1
  have hx0_eq : α ⬝ᵥ x0 = β := (mem_face_set_iff.mp hx0).2
  have hx0_add_mem : x0 + r ∈ P := by
    -- Move one step along the recession direction from the face point.
    simpa using (mem_recessionCone_iff.mp hr) hx0P 1 zero_le_one
  have hx0_add_face : x0 + r ∈ face_set P α β := by
    -- The zero-slope hypothesis keeps the translate on the same supporting hyperplane.
    refine (mem_face_set_iff).2 ⟨hx0_add_mem, ?_⟩
    calc
      α ⬝ᵥ (x0 + r) = α ⬝ᵥ x0 + α ⬝ᵥ r := by
        simp [dotProduct_add]
      _ = β + 0 := by rw [hx0_eq, hzero]
      _ = β := by ring
  -- The direction space is generated by differences of points in the affine span of the face.
  simpa [vsub_eq_sub] using
    (AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ (face_set P α β) hx0_add_face)
      (subset_affineSpan ℝ (face_set P α β) hx0))

/-- Each projected anchored active lifted row is a direction of the
equality face `face_set P α β`. -/
private lemma projected_selected_row_mem_faceSet_direction
    {n p q : ℕ}
    {P : Set (Fin n → ℝ)}
    (V : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin q) ℝ)
    (hvertices : Set.range Vᵀ = P.extremePoints ℝ)
    (hrays : ∀ j : Fin q, IsExtremeRayOfPointedPolyhedron P (Rᵀ j))
    {α : Fin n → ℝ}
    {β : ℝ}
    {I : Fin n ↪ Fin (p + q)}
    (hI_active :
      ∀ k : Fin n,
        ((lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose *ᵥ Fin.snoc α (-β)) (I k) = 0)
    {k0 : Fin n}
    {i0 : Fin p}
    (hk0 : I k0 = finSumFinEquiv (Sum.inl i0))
    (t : Fin (n - 1)) :
    let hn_cast : (n - 1) + 1 = n := fin_sub_one_add_one_eq k0
    let pivot : Fin ((n - 1) + 1) := Fin.cast hn_cast.symm k0
    let skip : Fin (n - 1) → Fin n := fun s ↦ Fin.cast hn_cast (pivot.succAboveEmb s)
    let u : Fin n → Fin (n + 1) → ℝ :=
      fun k ↦ (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (I k)
    let z : Fin (n - 1) → Fin (n + 1) → ℝ :=
      fun s ↦ u (skip s) - (u (skip s)) (Fin.last n) • u k0
    let w : Fin (n - 1) → Fin n → ℝ :=
      fun s i ↦ z s i.castSucc
    w t ∈ (affineSpan ℝ (face_set P α β)).direction := by
  have hn_cast : (n - 1) + 1 = n := fin_sub_one_add_one_eq k0
  let pivot : Fin ((n - 1) + 1) := Fin.cast hn_cast.symm k0
  let skip : Fin (n - 1) → Fin n := fun s ↦ Fin.cast hn_cast (pivot.succAboveEmb s)
  let u : Fin n → Fin (n + 1) → ℝ := fun k ↦ (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (I k)
  let z : Fin (n - 1) → Fin (n + 1) → ℝ :=
    fun s ↦ u (skip s) - (u (skip s)) (Fin.last n) • u k0
  let w : Fin (n - 1) → Fin n → ℝ := fun s i ↦ z s i.castSucc
  have hk0_active :
      ((lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose *ᵥ Fin.snoc α (-β))
          (finSumFinEquiv (Sum.inl i0)) = 0 := by
    simpa [hk0] using hI_active k0
  have hi0 : (α ᵥ* V) i0 = β :=
    (liftedVertexRay_vertexRow_active_iff V R α β i0).1 hk0_active
  have hx0 : Vᵀ i0 ∈ face_set P α β := mem_faceSet_of_tightVertex hvertices hi0
  cases hsplit : finSumFinEquiv.symm (I (skip t)) with
  | inl i =>
      have hIt : I (skip t) = finSumFinEquiv (Sum.inl i) := by
        simpa using congrArg finSumFinEquiv hsplit
      have hi_active :
          ((lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose *ᵥ Fin.snoc α (-β))
              (finSumFinEquiv (Sum.inl i)) = 0 := by
        simpa [hIt] using hI_active (skip t)
      have hi : (α ᵥ* V) i = β :=
        (liftedVertexRay_vertexRow_active_iff V R α β i).1 hi_active
      have hxi : Vᵀ i ∈ face_set P α β := mem_faceSet_of_tightVertex hvertices hi
      have hrow_explicit :
          (fun s ↦
            (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (I (skip t)) s.castSucc -
              (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (I (skip t)) (Fin.last n) *
                (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (I k0) s.castSucc) =
            Vᵀ i - Vᵀ i0 := by
        ext s
        simp [hIt, hk0, lifted_vertex_ray_matrix, Matrix.fromCols, Matrix.of_apply]
      have hrow : w t = Vᵀ i - Vᵀ i0 := by
        simpa [w, z, u] using hrow_explicit
      have hdir :
          Vᵀ i - Vᵀ i0 ∈ (affineSpan ℝ (face_set P α β)).direction := by
        -- Two tight vertices determine a direction of the common equality face.
        simpa [vsub_eq_sub] using
          (AffineSubspace.vsub_mem_direction
            (subset_affineSpan ℝ (face_set P α β) hxi)
            (subset_affineSpan ℝ (face_set P α β) hx0))
      change w t ∈ (affineSpan ℝ (face_set P α β)).direction
      exact hrow.symm ▸ hdir
  | inr j =>
      have hIt : I (skip t) = finSumFinEquiv (Sum.inr j) := by
        simpa using congrArg finSumFinEquiv hsplit
      have hj_active :
          ((lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose *ᵥ Fin.snoc α (-β))
              (finSumFinEquiv (Sum.inr j)) = 0 := by
        simpa [hIt] using hI_active (skip t)
      have hj_zero : (α ᵥ* R) j = 0 :=
        (liftedVertexRay_rayRow_active_iff V R α β j).1 hj_active
      have hray : Rᵀ j ∈ recessionCone ℝ P :=
        (hrays j).isExtremeRay.mem
      have hrow_explicit :
          (fun s ↦
            (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (I (skip t)) s.castSucc -
              (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (I (skip t)) (Fin.last n) *
                (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (I k0) s.castSucc) =
            Rᵀ j := by
        ext s
        simp [hIt, hk0, lifted_vertex_ray_matrix, Matrix.fromCols, Matrix.of_apply]
      have hrow : w t = Rᵀ j := by
        simpa [w, z, u] using hrow_explicit
      have hdir : Rᵀ j ∈ (affineSpan ℝ (face_set P α β)).direction :=
        recession_direction_mem_faceSet_direction hx0 hray
          (by simpa [Matrix.vecMul, dotProduct] using hj_zero)
      change w t ∈ (affineSpan ℝ (face_set P α β)).direction
      exact hrow.symm ▸ hdir

/-- An extreme ray together with a tight listed vertex produces
`n - 1` linearly independent directions inside the equality face. -/
private lemma anchored_active_rows_give_face_direction_family
    {n p q : ℕ}
    {P : Set (Fin n → ℝ)}
    (V : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin q) ℝ)
    (hpolyhedron : is_polyhedron P)
    (hfull : affineSpan ℝ P = ⊤)
    (hpointed : is_pointed ℝ P)
    (hvertices : Set.range Vᵀ = P.extremePoints ℝ)
    (hrays : ∀ j : Fin q, IsExtremeRayOfPointedPolyhedron P (Rᵀ j))
    (h_extreme_rep :
      ∀ r : Fin n → ℝ, IsExtremeRayOfPointedPolyhedron P r →
        ∃ j : Fin q, SameRay ℝ r (Rᵀ j))
    {α : Fin n → ℝ}
    {β : ℝ}
    (hExtreme : IsExtremeRayOfCone (vertexRayDualCone V R) (α, β))
    (htight : ∃ i : Fin p, (α ᵥ* V) i = β) :
    ∃ w : Fin (n - 1) → Fin n → ℝ,
      LinearIndependent ℝ w ∧
        ∀ t : Fin (n - 1), w t ∈ (affineSpan ℝ (face_set P α β)).direction := by
  have hαβ_ne : (α, β) ≠ 0 := extremeRay_ne_zero hExtreme
  obtain ⟨I, hI_active, hI_linearIndependent⟩ :=
    exists_liftedActiveRows_of_vertexRayDualExtremeRay
      V R hpolyhedron hfull hpointed hvertices hrays h_extreme_rep hExtreme
  obtain ⟨k0, i0, hk0⟩ :=
    selected_active_rows_contain_vertex_anchor
      V R hI_active hI_linearIndependent hαβ_ne htight
  have hn_cast : (n - 1) + 1 = n := fin_sub_one_add_one_eq k0
  let pivot : Fin ((n - 1) + 1) := Fin.cast hn_cast.symm k0
  let skip : Fin (n - 1) → Fin n := fun s ↦ Fin.cast hn_cast (pivot.succAboveEmb s)
  let u : Fin n → Fin (n + 1) → ℝ := fun k ↦ (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (I k)
  let z : Fin (n - 1) → Fin (n + 1) → ℝ :=
    fun s ↦ u (skip s) - (u (skip s)) (Fin.last n) • u k0
  let w : Fin (n - 1) → Fin n → ℝ := fun s i ↦ z s i.castSucc
  refine ⟨w, ?_, ?_⟩
  · -- The anchored `succAbove` projection preserves the selected-row independence.
    simpa [w, z, u, skip, pivot, hn_cast] using
      (anchored_rows_linearIndependent_after_projection
        V R hk0 hI_linearIndependent)
  · intro t
    -- Each projected row is already identified as a direction of the equality face.
    simpa [w, z, u, skip, pivot, hn_cast] using
      (projected_selected_row_mem_faceSet_direction
        V R hvertices hrays hI_active hk0 t)

/-- An extreme ray of the lifted dual cone that is tight on a listed
vertex cuts out a codimension-one equality face. -/
private lemma faceSet_codim_of_extremeRay_and_tightVertex
    {n p q : ℕ}
    {P : Set (Fin n → ℝ)}
    (V : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin q) ℝ)
    (hpolyhedron : is_polyhedron P)
    (hfull : affineSpan ℝ P = ⊤)
    (hpointed : is_pointed ℝ P)
    (hvertices : Set.range Vᵀ = P.extremePoints ℝ)
    (hrays : ∀ j : Fin q, IsExtremeRayOfPointedPolyhedron P (Rᵀ j))
    (h_extreme_rep :
      ∀ r : Fin n → ℝ, IsExtremeRayOfPointedPolyhedron P r →
        ∃ j : Fin q, SameRay ℝ r (Rᵀ j))
    {α : Fin n → ℝ}
    {β : ℝ}
    (hExtreme : IsExtremeRayOfCone (vertexRayDualCone V R) (α, β))
    (htight : ∃ i : Fin p, (α ᵥ* V) i = β) :
    Module.finrank ℝ (affineSpan ℝ (face_set P α β)).direction + 1 =
      Module.finrank ℝ (affineSpan ℝ P).direction := by
  rcases htight with ⟨i0, hi0⟩
  have hx0 : Vᵀ i0 ∈ face_set P α β := mem_faceSet_of_tightVertex hvertices hi0
  obtain ⟨w, hw_linearIndependent, hw_mem⟩ :=
    anchored_active_rows_give_face_direction_family
      V R hpolyhedron hfull hpointed hvertices hrays h_extreme_rep hExtreme ⟨i0, hi0⟩
  let S : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range w)
  have hS_le : S ≤ (affineSpan ℝ (face_set P α β)).direction := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨t, rfl⟩
    exact hw_mem t
  have hS_finrank : Module.finrank ℝ S = n - 1 := by
    -- The anchored family contributes `n - 1` independent face directions.
    simpa [S] using finrank_span_eq_card (R := ℝ) (b := w) hw_linearIndependent
  have hdir_lower :
      n - 1 ≤ Module.finrank ℝ (affineSpan ℝ (face_set P α β)).direction := by
    simpa [hS_finrank] using (Submodule.finrank_mono hS_le)
  have hα_ne : α ≠ 0 := by
    have hαβ_ne : (α, β) ≠ 0 := extremeRay_ne_zero hExtreme
    intro hα_zero
    have hβ_zero : β = 0 := by
      simpa [hα_zero, Matrix.vecMul, dotProduct] using hi0.symm
    exact hαβ_ne (by ext <;> simp [hα_zero, hβ_zero])
  have hdir_le :
      (affineSpan ℝ (face_set P α β)).direction ≤
        LinearMap.ker (dotProductStrongDual α).toLinearMap :=
    faceSet_direction_le_dotProduct_ker hx0
  have hker_finrank :
      Module.finrank ℝ (LinearMap.ker (dotProductStrongDual α).toLinearMap) = n - 1 := by
    have hker_add_one :
        Module.finrank ℝ (LinearMap.ker (dotProductStrongDual α).toLinearMap) + 1 = n := by
      exact finrank_ker_dotProductStrongDual_add_one_eq hα_ne
    exact Nat.eq_sub_of_add_eq hker_add_one
  have hdir_upper :
      Module.finrank ℝ (affineSpan ℝ (face_set P α β)).direction ≤ n - 1 := by
    simpa [hker_finrank] using (Submodule.finrank_mono hdir_le)
  have hdir_finrank :
      Module.finrank ℝ (affineSpan ℝ (face_set P α β)).direction = n - 1 :=
    le_antisymm hdir_upper hdir_lower
  have hambient :
      Module.finrank ℝ (affineSpan ℝ P).direction = n := by
    rw [hfull, AffineSubspace.direction_top, finrank_top, Module.finrank_fintype_fun_eq_card]
    simp
  have hn_pos : 0 < n := fin_dim_pos_of_ne_zero_vector hα_ne
  rw [hdir_finrank, hambient]
  exact Nat.sub_add_cancel (Nat.succ_le_of_lt hn_pos)

/-- A facet-defining inequality cannot have zero coefficient pair,
because the zero pair cuts out all of `P` rather than a proper face. -/
private lemma pair_ne_zero_of_facet_defining_inequality
    {n : ℕ}
    {P : Set (Fin n → ℝ)}
    {α : Fin n → ℝ}
    {β : ℝ}
    (hfacet : facet_defining_inequality P α β) :
    (α, β) ≠ 0 := by
  have hssubset :
      face_set P α β ⊂ P :=
    (is_proper_face_iff.mp
      (is_facet_to_is_proper_face (facet_defining_inequality_is_facet hfacet))).2.2
  intro hzero
  cases hzero
  -- The zero inequality exposes the whole polyhedron, contradicting facet properness.
  have hface_all : face_set P (0 : Fin n → ℝ) 0 = P := by
    ext x
    simp [mem_face_set_iff, dotProduct]
  exact hssubset.ne hface_all

/-- Scaling a valid inequality by a nonnegative scalar preserves
validity. -/
private lemma valid_inequality_smul_nonneg
    {n : ℕ}
    {P : Set (Fin n → ℝ)}
    {c : Fin n → ℝ}
    {δ t : ℝ}
    (hvalid : is_valid_inequality P c δ)
    (ht : 0 ≤ t) :
    is_valid_inequality P (t • c) (t * δ) := by
  apply is_valid_inequality_iff.mpr
  intro x hx
  -- Multiply the original inequality by the nonnegative scalar `t`.
  calc
    (t • c) ⬝ᵥ x = t * (c ⬝ᵥ x) := by
      simp [dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    _ ≤ t * δ := mul_le_mul_of_nonneg_left ((is_valid_inequality_iff.mp hvalid) hx) ht

/-- If a nonzero valid inequality defines a face containing a facet,
then that larger face must equal the facet. -/
private lemma facet_face_eq_of_subset_of_valid_inequality_nonzero
    {n : ℕ}
    {P : Set (Fin n → ℝ)}
    {c d : Fin n → ℝ}
    {δ ε : ℝ}
    (hfull : affineSpan ℝ P = ⊤)
    (hfacet : is_facet P (face_set P c δ))
    (hvalid : is_valid_inequality P d ε)
    (hde_ne : (d, ε) ≠ 0)
    (hsub : face_set P c δ ⊆ face_set P d ε) :
    face_set P d ε = face_set P c δ := by
  obtain ⟨xF, hxF⟩ :=
    (is_proper_face_iff.mp (is_facet_to_is_proper_face hfacet)).2.1
  have hface_nonempty : (face_set P d ε).Nonempty := ⟨xF, hsub hxF⟩
  have hproper :
      is_proper_face P (face_set P d ε) :=
    proper_face_of_valid_nonzero_of_full_span
      hvalid hfull hde_ne hface_nonempty
  -- Maximality of the facet upgrades the face inclusion to equality.
  exact is_facet_maximal hfacet hproper hsub

/-- Each positive summand in a proper conic decomposition of a
facet-defining inequality exposes the same facet after scaling. -/
private lemma decomposition_summand_faces_eq_facet
    {n p q : ℕ}
    {P : Set (Fin n → ℝ)}
    (V : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin q) ℝ)
    (hpolyhedron : is_polyhedron P)
    (hfull : affineSpan ℝ P = ⊤)
    (hpointed : is_pointed ℝ P)
    (hvertices : Set.range Vᵀ = P.extremePoints ℝ)
    (hrays : ∀ j : Fin q, IsExtremeRayOfPointedPolyhedron P (Rᵀ j))
    (h_extreme_rep :
      ∀ r : Fin n → ℝ, IsExtremeRayOfPointedPolyhedron P r →
        ∃ j : Fin q, SameRay ℝ r (Rᵀ j))
    {α : Fin n → ℝ}
    {β μ₁ μ₂ : ℝ}
    {u₁ u₂ : (Fin n → ℝ) × ℝ}
    (hfacet : facet_defining_inequality P α β)
    (hu₁ : u₁ ∈ vertexRayDualCone V R)
    (hu₂ : u₂ ∈ vertexRayDualCone V R)
    (hu₁_ne : u₁ ≠ 0)
    (hu₂_ne : u₂ ≠ 0)
    (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂)
    (hdecomp : (α, β) = μ₁ • u₁ + μ₂ • u₂) :
    face_set P (μ₁ • u₁.1) (μ₁ * u₁.2) = face_set P α β ∧
      face_set P (μ₂ • u₂.1) (μ₂ * u₂.2) = face_set P α β := by
  have hvalid : is_valid_inequality P α β := facet_defining_inequality_valid hfacet
  have hfacet_face : is_facet P (face_set P α β) := facet_defining_inequality_is_facet hfacet
  have hvalid_u₁ : is_valid_inequality P u₁.1 u₁.2 :=
    validInequality_of_mem_vertexRayDualCone
      hpolyhedron hfull hpointed hvertices hrays h_extreme_rep hu₁
  have hvalid_u₂ : is_valid_inequality P u₂.1 u₂.2 :=
    validInequality_of_mem_vertexRayDualCone
      hpolyhedron hfull hpointed hvertices hrays h_extreme_rep hu₂
  have hvalid_d₁ : is_valid_inequality P (μ₁ • u₁.1) (μ₁ * u₁.2) :=
    valid_inequality_smul_nonneg hvalid_u₁ (le_of_lt hμ₁)
  have hvalid_d₂ : is_valid_inequality P (μ₂ • u₂.1) (μ₂ * u₂.2) :=
    valid_inequality_smul_nonneg hvalid_u₂ (le_of_lt hμ₂)
  have hd₁_ne : (μ₁ • u₁.1, μ₁ * u₁.2) ≠ 0 := by
    intro hd₁_zero
    apply hu₁_ne
    have hsmul_zero : μ₁ • u₁ = 0 := by
      cases u₁
      simpa [smul_eq_mul] using hd₁_zero
    exact (smul_eq_zero.mp hsmul_zero).resolve_left hμ₁.ne'
  have hd₂_ne : (μ₂ • u₂.1, μ₂ * u₂.2) ≠ 0 := by
    intro hd₂_zero
    apply hu₂_ne
    have hsmul_zero : μ₂ • u₂ = 0 := by
      cases u₂
      simpa [smul_eq_mul] using hd₂_zero
    exact (smul_eq_zero.mp hsmul_zero).resolve_left hμ₂.ne'
  have hα :
      α = (μ₁ • u₁).1 + (μ₂ • u₂).1 := congrArg Prod.fst hdecomp
  have hβ :
      β = (μ₁ • u₁).2 + (μ₂ • u₂).2 := congrArg Prod.snd hdecomp
  have hsub₁ :
      face_set P α β ⊆ face_set P (μ₁ • u₁.1) (μ₁ * u₁.2) := by
    intro x hx
    have hx_sum :
        x ∈ face_set P ((μ₁ • u₁).1 + (μ₂ • u₂).1) ((μ₁ • u₁).2 + (μ₂ • u₂).2) := by
      simpa [hα, hβ] using hx
    exact (sum_tight_implies_component_tight hvalid_d₁ hvalid_d₂ hx_sum).1
  have hsub₂ :
      face_set P α β ⊆ face_set P (μ₂ • u₂.1) (μ₂ * u₂.2) := by
    intro x hx
    have hx_sum :
        x ∈ face_set P ((μ₁ • u₁).1 + (μ₂ • u₂).1) ((μ₁ • u₁).2 + (μ₂ • u₂).2) := by
      simpa [hα, hβ] using hx
    exact (sum_tight_implies_component_tight hvalid_d₁ hvalid_d₂ hx_sum).2
  refine
    ⟨facet_face_eq_of_subset_of_valid_inequality_nonzero hfull hfacet_face hvalid_d₁ hd₁_ne hsub₁,
      facet_face_eq_of_subset_of_valid_inequality_nonzero hfull hfacet_face hvalid_d₂ hd₂_ne
        hsub₂⟩

/-- If a facet-defining inequality decomposes as a positive sum of two
dual-cone rays, then each summand lies on the same ray as the original pair. -/
private lemma decomposition_summands_sameRay_of_facet
    {n p q : ℕ}
    {P : Set (Fin n → ℝ)}
    (V : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin q) ℝ)
    (hpolyhedron : is_polyhedron P)
    (hfull : affineSpan ℝ P = ⊤)
    (hpointed : is_pointed ℝ P)
    (hvertices : Set.range Vᵀ = P.extremePoints ℝ)
    (hrays : ∀ j : Fin q, IsExtremeRayOfPointedPolyhedron P (Rᵀ j))
    (h_extreme_rep :
      ∀ r : Fin n → ℝ, IsExtremeRayOfPointedPolyhedron P r →
        ∃ j : Fin q, SameRay ℝ r (Rᵀ j))
    {α : Fin n → ℝ}
    {β μ₁ μ₂ : ℝ}
    {u₁ u₂ : (Fin n → ℝ) × ℝ}
    (hfacet : facet_defining_inequality P α β)
    (hu₁ : u₁ ∈ vertexRayDualCone V R)
    (hu₂ : u₂ ∈ vertexRayDualCone V R)
    (hu₁_ne : u₁ ≠ 0)
    (hu₂_ne : u₂ ≠ 0)
    (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂)
    (hdecomp : (α, β) = μ₁ • u₁ + μ₂ • u₂) :
    SameRay ℝ u₁ (α, β) ∧ SameRay ℝ u₂ (α, β) := by
  have hvalid : is_valid_inequality P α β := facet_defining_inequality_valid hfacet
  have hfacet_face : is_facet P (face_set P α β) := facet_defining_inequality_is_facet hfacet
  have hαβ_ne : (α, β) ≠ 0 := pair_ne_zero_of_facet_defining_inequality hfacet
  have hvalid_u₁ : is_valid_inequality P u₁.1 u₁.2 :=
    validInequality_of_mem_vertexRayDualCone
      hpolyhedron hfull hpointed hvertices hrays h_extreme_rep hu₁
  have hvalid_u₂ : is_valid_inequality P u₂.1 u₂.2 :=
    validInequality_of_mem_vertexRayDualCone
      hpolyhedron hfull hpointed hvertices hrays h_extreme_rep hu₂
  have hvalid_d₁ : is_valid_inequality P (μ₁ • u₁.1) (μ₁ * u₁.2) :=
    valid_inequality_smul_nonneg hvalid_u₁ (le_of_lt hμ₁)
  have hvalid_d₂ : is_valid_inequality P (μ₂ • u₂.1) (μ₂ * u₂.2) :=
    valid_inequality_smul_nonneg hvalid_u₂ (le_of_lt hμ₂)
  have hd₁_ne : (μ₁ • u₁.1, μ₁ * u₁.2) ≠ 0 := by
    intro hd₁_zero
    apply hu₁_ne
    have hsmul_zero : μ₁ • u₁ = 0 := by
      cases u₁
      simpa [smul_eq_mul] using hd₁_zero
    exact (smul_eq_zero.mp hsmul_zero).resolve_left hμ₁.ne'
  have hd₂_ne : (μ₂ • u₂.1, μ₂ * u₂.2) ≠ 0 := by
    intro hd₂_zero
    apply hu₂_ne
    have hsmul_zero : μ₂ • u₂ = 0 := by
      cases u₂
      simpa [smul_eq_mul] using hd₂_zero
    exact (smul_eq_zero.mp hsmul_zero).resolve_left hμ₂.ne'
  obtain ⟨hface₁, hface₂⟩ :=
    decomposition_summand_faces_eq_facet
      V R hpolyhedron hfull hpointed hvertices hrays h_extreme_rep
      hfacet hu₁ hu₂ hu₁_ne hu₂_ne hμ₁ hμ₂ hdecomp
  obtain ⟨t₁, ht₁_pos, ht₁_eq⟩ :=
    sameFacet_validInequalities_pos_smul
      hpolyhedron hfull hvalid hvalid_d₁ hfacet_face hface₁.symm hαβ_ne hd₁_ne
  obtain ⟨t₂, ht₂_pos, ht₂_eq⟩ :=
    sameFacet_validInequalities_pos_smul
      hpolyhedron hfull hvalid hvalid_d₂ hfacet_face hface₂.symm hαβ_ne hd₂_ne
  have ht₁_eq' : μ₁ • u₁ = t₁ • (α, β) := by
    cases u₁
    simpa [smul_eq_mul] using ht₁_eq
  have ht₂_eq' : μ₂ • u₂ = t₂ • (α, β) := by
    cases u₂
    simpa [smul_eq_mul] using ht₂_eq
  have hs₁_scaled : SameRay ℝ (μ₁ • u₁) (α, β) := by
    rw [ht₁_eq']
    exact SameRay.sameRay_pos_smul_left (α, β) ht₁_pos
  have hs₂_scaled : SameRay ℝ (μ₂ • u₂) (α, β) := by
    rw [ht₂_eq']
    exact SameRay.sameRay_pos_smul_left (α, β) ht₂_pos
  have hs₁ : SameRay ℝ u₁ (α, β) :=
    SameRay.trans (SameRay.sameRay_pos_smul_right u₁ hμ₁) hs₁_scaled
      (fun hzero ↦ Or.inl ((smul_eq_zero.mp hzero).resolve_left hμ₁.ne'))
  have hs₂ : SameRay ℝ u₂ (α, β) :=
    SameRay.trans (SameRay.sameRay_pos_smul_right u₂ hμ₂) hs₂_scaled
      (fun hzero ↦ Or.inl ((smul_eq_zero.mp hzero).resolve_left hμ₂.ne'))
  exact ⟨hs₁, hs₂⟩

/-- Given all vertices and a representative family of extreme recession rays of a
full-dimensional pointed polyhedron, a pair `(α, β)` defines a facet exactly when it
generates an extreme ray of the signed cone and attains equality at a listed vertex. -/
theorem facet_defining_iff_vertexRayDual_extremeRay_and_tight
    {n p q : ℕ}
    (P : Set (Fin n → ℝ))
    (V : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin q) ℝ)
    (hpolyhedron : is_polyhedron P)
    (hfull : affineSpan ℝ P = ⊤)
    (hpointed : is_pointed ℝ P)
    (hvertices : Set.range Vᵀ = P.extremePoints ℝ)
    (hrays : ∀ j : Fin q, IsExtremeRayOfPointedPolyhedron P (Rᵀ j))
    (h_extreme_rep :
      ∀ r : Fin n → ℝ, IsExtremeRayOfPointedPolyhedron P r →
        ∃ j : Fin q, SameRay ℝ r (Rᵀ j))
    (α : Fin n → ℝ)
    (β : ℝ) :
    facet_defining_inequality P α β ↔
      IsExtremeRayOfCone (vertexRayDualCone V R) (α, β) ∧
        ∃ i : Fin p, (α ᵥ* V) i = β := by
  constructor
  · intro hfacet
    have hvalid : is_valid_inequality P α β := facet_defining_inequality_valid hfacet
    have hdual : (α, β) ∈ vertexRayDualCone V R :=
      mem_vertexRayDualCone_of_validInequality
        hfull hvertices hrays hvalid
    have hfacet_face : is_facet P (face_set P α β) :=
      facet_defining_inequality_is_facet hfacet
    have hαβ_ne : (α, β) ≠ 0 := pair_ne_zero_of_facet_defining_inequality hfacet
    obtain ⟨xF, hxF⟩ :=
      (is_proper_face_iff.mp (is_facet_to_is_proper_face hfacet_face)).2.1
    have htight : ∃ i : Fin p, (α ᵥ* V) i = β :=
      exists_tightVertex_of_faceSet_point
        V R hpolyhedron hfull hpointed hvertices hrays h_extreme_rep hxF hdual
    refine ⟨?_, htight⟩
    refine
      (isExtremeRayOfCone_iff_not_proper_conic_combination_of_distinct_rays
        (⟨vertexRayDualPointedCone V R, coe_vertexRayDualPointedCone V R⟩) hdual hαβ_ne).2 ?_
    intro hproper
    rcases hproper with
      ⟨u₁, u₂, hu₁, hu₂, hu₁_ne, hu₂_ne, hnot_same, μ₁, μ₂, hμ₁, hμ₂, hdecomp⟩
    obtain ⟨hs₁, hs₂⟩ :=
      decomposition_summands_sameRay_of_facet
        V R hpolyhedron hfull hpointed hvertices hrays h_extreme_rep
        hfacet hu₁ hu₂ hu₁_ne hu₂_ne hμ₁ hμ₂ hdecomp
    exact hnot_same (SameRay.trans hs₁ hs₂.symm (fun hzero ↦ False.elim (hαβ_ne hzero)))
  · rintro ⟨hExtreme, htight⟩
    have hvalid : is_valid_inequality P α β :=
      validInequality_of_mem_vertexRayDualCone
        hpolyhedron hfull hpointed hvertices hrays h_extreme_rep
        (hExtreme.mem)
    have hface_nonempty : (face_set P α β).Nonempty :=
      faceSet_nonempty_of_exists_tightVertex hvertices htight
    have hcodim :
        Module.finrank ℝ (affineSpan ℝ (face_set P α β)).direction + 1 =
          Module.finrank ℝ (affineSpan ℝ P).direction :=
      faceSet_codim_of_extremeRay_and_tightVertex
        V R hpolyhedron hfull hpointed hvertices hrays h_extreme_rep hExtreme htight
    rcases hpolyhedron with ⟨m, A, b, rfl⟩
    obtain ⟨x0, hx0face⟩ := hface_nonempty
    have hP_nonempty : (primal_feasible_region A b).Nonempty := ⟨x0, (mem_face_set_iff.mp hx0face).1⟩
    have hface_nonempty' : (face_set (primal_feasible_region A b) α β).Nonempty := by
      simpa using faceSet_nonempty_of_exists_tightVertex hvertices htight
    refine (facet_defining_inequality_iff).2 ⟨hvalid, ?_⟩
    exact
      (is_facet_iff_nonempty_finrank_direction_affineSpan_add_one_eq
        A b hP_nonempty (face_set (primal_feasible_region A b) α β)
        (isExposed_face_set_of_valid_inequality hvalid)).2
        ⟨hface_nonempty', hcodim⟩

end MatrixPolyhedron

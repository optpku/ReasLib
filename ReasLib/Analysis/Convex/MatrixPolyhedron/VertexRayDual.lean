/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron.VertexRay
public import ReasLib.Analysis.Convex.MatrixPolyhedron.Homogenization
public import ReasLib.Optimization.Constraints.ValidInequality
import ReasLib.Analysis.Convex.MatrixPolyhedron.ActiveRows
import ReasLib.Optimization.Constraints.ExposedFace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dual cones of vertex and ray presentations

A linear inequality is valid on a vertex and ray presentation when its normal
satisfies the bound on each vertex and has nonpositive pairing with every ray.
For a full-dimensional pointed polyhedron with its vertices and representative
recession rays, the cone of these inequality pairs is pointed.

Appending the negative intercept to the normal gives homogeneous coordinates.
In these coordinates, tight vertices and rays are active matrix rows, and an
extreme ray of the inequality cone yields a full-rank selection of active rows.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 3.18.
-/

public section

open scoped BigOperators Matrix Pointwise

namespace MatrixPolyhedron

/-- The cone
`{(α, β) | α V - 1 β ≤ 0, α R ≤ 0}` attached to the vertex-ray presentation `(V, R)`. -/
@[expose] def vertexRayDualCone
    {n p q : ℕ}
    (V : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin q) ℝ) :
    Set ((Fin n → ℝ) × ℝ) :=
  {u : (Fin n → ℝ) × ℝ | u.1 ᵥ* V ≤ (fun _ ↦ u.2) ∧ u.1 ᵥ* R ≤ 0}

/-- The signed inequality cone of a vertex-ray presentation, bundled with its closure
under addition and nonnegative scaling and its zero element. -/
@[expose] def vertexRayDualPointedCone
    {n p q : ℕ}
    (V : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin n) (Fin q) ℝ) :
    PointedCone ℝ ((Fin n → ℝ) × ℝ) :=
  { carrier := vertexRayDualCone V R
    zero_mem' := by
      constructor <;> intro i <;> simp
    add_mem' := by
      rintro ⟨α, β⟩ ⟨γ, δ⟩ hαγ hβδ
      refine ⟨?_, ?_⟩
      · intro i
        simpa [Matrix.vecMul, dotProduct, Finset.sum_add_distrib, add_mul, Pi.add_apply,
          add_comm, add_left_comm, add_assoc] using add_le_add (hαγ.1 i) (hβδ.1 i)
      · intro j
        simpa [Matrix.vecMul, dotProduct, Finset.sum_add_distrib, add_mul, Pi.add_apply,
          add_comm, add_left_comm, add_assoc] using add_le_add (hαγ.2 j) (hβδ.2 j)
    smul_mem' := by
      rintro a ⟨α, β⟩ hαβ
      change (a.1 • α, a.1 • β) ∈ vertexRayDualCone V R
      refine ⟨?_, ?_⟩
      · intro i
        change (((a.1 : ℝ) • α) ᵥ* V) i ≤ a.1 * β
        rw [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hαβ.1 i) a.2
      · intro j
        change (((a.1 : ℝ) • α) ᵥ* R) j ≤ 0
        rw [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos a.2 (show (α ᵥ* R) j ≤ 0 from hαβ.2 j) }

/-- The bundled signed cone has the carrier of vertex bounds and nonpositive ray slopes. -/
theorem coe_vertexRayDualPointedCone
    {n p q : ℕ}
    (V : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin n) (Fin q) ℝ) :
    (vertexRayDualPointedCone V R : Set ((Fin n → ℝ) × ℝ)) = vertexRayDualCone V R :=
  rfl

/-- The cone of signed inequality pairs for the columns of `V` and `R` admits a
pointed-cone bundle with that carrier. -/
private lemma vertex_ray_dual_cone_as_pointedCone
    {n p q : ℕ}
    (V : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin q) ℝ) :
    ∃ K : PointedCone ℝ ((Fin n → ℝ) × ℝ),
      (K : Set ((Fin n → ℝ) × ℝ)) = vertexRayDualCone V R := by
  exact ⟨vertexRayDualPointedCone V R, coe_vertexRayDualPointedCone V R⟩

/-- A full-dimensional subset of `ℝ^n` is nonempty. -/
private lemma nonempty_of_affineSpan_eq_top
    {n : ℕ} {P : Set (Fin n → ℝ)}
    (hfull : affineSpan ℝ P = ⊤) :
    P.Nonempty := by
  by_contra hP
  rw [Set.not_nonempty_iff_eq_empty] at hP
  simp [hP] at hfull

/-- If a linear inequality is bounded above by `β` at a point `x` and at
every recession translate `x + a • r`, then the ray contribution `α · r` is nonpositive. -/
private lemma dotProduct_nonpos_of_bound_at_point_and_translate
    {n : ℕ}
    {P : Set (Fin n → ℝ)}
    {α r : Fin n → ℝ}
    {β : ℝ}
    (hP_nonempty : P.Nonempty)
    (hvalid : is_valid_inequality P α β)
    (hr : r ∈ recessionCone ℝ P) :
    α ⬝ᵥ r ≤ 0 := by
  obtain ⟨x0, hx0P⟩ := hP_nonempty
  rw [mem_recessionCone_iff] at hr
  -- If the recession slope were positive, a long enough recession step would violate validity.
  by_contra hnot
  have hslope_pos : 0 < α ⬝ᵥ r := lt_of_not_ge hnot
  let a : ℝ := (β - α ⬝ᵥ x0 + 1) / (α ⬝ᵥ r)
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    have hx0_valid : α ⬝ᵥ x0 ≤ β := (is_valid_inequality_iff.mp hvalid) hx0P
    refine div_nonneg ?_ hslope_pos.le
    linarith
  have hxa : x0 + a • r ∈ P := hr hx0P a ha_nonneg
  have hvalid_a : α ⬝ᵥ (x0 + a • r) ≤ β := (is_valid_inequality_iff.mp hvalid) hxa
  have hdot : α ⬝ᵥ (x0 + a • r) = α ⬝ᵥ x0 + a * (α ⬝ᵥ r) := by
    simp [dotProduct_add, dotProduct_smul]
  have ha_mul : a * (α ⬝ᵥ r) = β - α ⬝ᵥ x0 + 1 := by
    dsimp [a]
    field_simp [hslope_pos.ne']
  rw [hdot, ha_mul] at hvalid_a
  linarith

/-- A valid inequality of a full-dimensional set satisfies the bounds at its listed
extreme points and has nonpositive slope on each listed extreme recession ray. -/
lemma mem_vertexRayDualCone_of_validInequality
    {n p q : ℕ}
    {P : Set (Fin n → ℝ)}
    {V : Matrix (Fin n) (Fin p) ℝ}
    {R : Matrix (Fin n) (Fin q) ℝ}
    (hfull : affineSpan ℝ P = ⊤)
    (hvertices : Set.range Vᵀ = P.extremePoints ℝ)
    (hrays : ∀ j : Fin q, IsExtremeRayOfPointedPolyhedron P (Rᵀ j))
    {α : Fin n → ℝ}
    {β : ℝ}
    (hvalid : is_valid_inequality P α β) :
    (α, β) ∈ vertexRayDualCone V R := by
  have hP_nonempty : P.Nonempty := nonempty_of_affineSpan_eq_top hfull
  refine ⟨?_, ?_⟩
  · intro i
    -- Each listed vertex lies in `P`, so validity gives the vertex-side inequality directly.
    have hvertex_mem : Vᵀ i ∈ P := by
      have hvertex_extreme : Vᵀ i ∈ P.extremePoints ℝ := by
        rw [← hvertices]
        exact Set.mem_range_self i
      exact extremePoints_subset hvertex_extreme
    have hle : α ⬝ᵥ Vᵀ i ≤ β := (is_valid_inequality_iff.mp hvalid) hvertex_mem
    simpa [Matrix.vecMul, dotProduct] using hle
  · intro j
    -- Each listed extreme ray is a recession direction, so a positive slope would violate
    -- validity along a long enough recession translate.
    have hray_mem_recession : Rᵀ j ∈ recessionCone ℝ P := by
      exact (hrays j).isExtremeRay.mem
    have hray_nonpos : α ⬝ᵥ Rᵀ j ≤ 0 := by
      exact dotProduct_nonpos_of_bound_at_point_and_translate hP_nonempty hvalid hray_mem_recession
    simpa [Matrix.vecMul, dotProduct] using hray_nonpos

/-- Every pair in `vertexRayDualCone V R` defines a valid inequality
for the represented polyhedron `P`. -/
lemma validInequality_of_mem_vertexRayDualCone
    {n p q : ℕ}
    {P : Set (Fin n → ℝ)}
    {V : Matrix (Fin n) (Fin p) ℝ}
    {R : Matrix (Fin n) (Fin q) ℝ}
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
    (hdual : (α, β) ∈ vertexRayDualCone V R) :
    is_valid_inequality P α β := by
  apply is_valid_inequality_iff.mpr
  intro x hx
  rcases exists_vertexRayLiftedFeasible_of_mem
      P V R hpolyhedron hpointed hvertices hrays h_extreme_rep hx with
    ⟨lam, mu, hfeas⟩
  have hx_repr : x = V *ᵥ lam + R *ᵥ mu := hfeas.eq_repr
  have hvertex_part : α ⬝ᵥ (V *ᵥ lam) ≤ β := by
    calc
      α ⬝ᵥ (V *ᵥ lam) = (α ᵥ* V) ⬝ᵥ lam := by
        rw [Matrix.dotProduct_mulVec]
      _ = ∑ i, (α ᵥ* V) i * lam i := by
        simp [dotProduct]
      _ ≤ ∑ i, β * lam i := by
        refine Finset.sum_le_sum ?_
        intro i hi
        simpa [mul_comm] using
          mul_le_mul_of_nonneg_left (hdual.1 i) (hfeas.lambda_nonneg i)
      _ = β * ∑ i, lam i := by
        rw [Finset.mul_sum]
      _ = β := by
        rw [hfeas.lambda_sum_one, mul_one]
  have hray_part : α ⬝ᵥ (R *ᵥ mu) ≤ 0 := by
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
  calc
    α ⬝ᵥ x = α ⬝ᵥ (V *ᵥ lam + R *ᵥ mu) := by rw [hx_repr]
    _ = α ⬝ᵥ (V *ᵥ lam) + α ⬝ᵥ (R *ᵥ mu) := by simp [dotProduct_add]
    _ ≤ β + 0 := add_le_add hvertex_part hray_part
    _ = β := by ring

/-- For a full-dimensional pointed polyhedron, the signed cone defined by all vertices and a
representative family of extreme recession rays has zero lineality. -/
theorem vertexRayDualCone_pointed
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
        ∃ j : Fin q, SameRay ℝ r (Rᵀ j)) :
    is_pointed ℝ (vertexRayDualCone V R) :=
  by
    rw [is_pointed_iff_eq_zero_of_mem_linealitySpace]
    intro u hu
    rcases u with ⟨α, β⟩
    have hzero_mem : ((0 : Fin n → ℝ), (0 : ℝ)) ∈ vertexRayDualCone V R := by
      constructor <;> intro i <;> simp
    rw [mem_linealitySpace_iff] at hu
    have hu_pos : (α, β) ∈ vertexRayDualCone V R := by
      simpa using hu hzero_mem 1
    have hu_neg : (-α, -β) ∈ vertexRayDualCone V R := by
      simpa using hu hzero_mem (-1)
    have hvalid_pos :
        is_valid_inequality P α β :=
      validInequality_of_mem_vertexRayDualCone
        hpolyhedron hfull hpointed hvertices hrays h_extreme_rep hu_pos
    have hvalid_neg :
        is_valid_inequality P (-α) (-β) :=
      validInequality_of_mem_vertexRayDualCone
        hpolyhedron hfull hpointed hvertices hrays h_extreme_rep hu_neg
    have hsubset : P ⊆ {x : Fin n → ℝ | α ⬝ᵥ x = β} := by
      intro x hx
      have hle : α ⬝ᵥ x ≤ β := (is_valid_inequality_iff.mp hvalid_pos) hx
      have hge : β ≤ α ⬝ᵥ x := by
        have hneg : -(α ⬝ᵥ x) ≤ -β := by
          simpa only [neg_dotProduct] using (is_valid_inequality_iff.mp hvalid_neg) hx
        linarith
      exact le_antisymm hle hge
    have hspan_subset :
        (affineSpan ℝ P : Set (Fin n → ℝ)) ⊆ {x : Fin n → ℝ | α ⬝ᵥ x = β} :=
      affineSpan_subset_hyperplane_of_subset hsubset
    have hall : ∀ x : Fin n → ℝ, α ⬝ᵥ x = β := by
      intro x
      have hx_aff : x ∈ affineSpan ℝ P := by
        rw [hfull]
        simp
      exact hspan_subset hx_aff
    have hβ : β = 0 := by
      simpa using (hall 0).symm
    have hα : α = 0 := by
      ext i
      have hi := hall (Pi.single i 1)
      simpa [hβ, dotProduct, Pi.single_apply] using hi
    ext <;> simp [hα, hβ]

/-- The vertex rows of the transposed lifted matrix evaluate
`Fin.snoc α (-β)` as the inequalities `α ᵥ* V ≤ β`. -/
lemma liftedVertexRay_vertexRow_eval
    {n p q : ℕ}
    (V : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin q) ℝ)
    (α : Fin n → ℝ)
    (β : ℝ)
    (i : Fin p) :
    ((lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose *ᵥ Fin.snoc α (-β))
        (finSumFinEquiv (Sum.inl i)) =
      (α ᵥ* V) i - β := by
  -- Expand the `i`-th lifted vertex row and evaluate it on the homogenized signed pair.
  simp [lifted_vertex_ray_matrix, Matrix.fromCols, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Matrix.vecMul, Fin.sum_univ_castSucc, sub_eq_add_neg, add_comm, mul_comm]

/-- The ray rows of the transposed lifted matrix evaluate
`Fin.snoc α (-β)` as the inequalities `α ᵥ* R ≤ 0`. -/
lemma liftedVertexRay_rayRow_eval
    {n p q : ℕ}
    (V : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin q) ℝ)
    (α : Fin n → ℝ)
    (β : ℝ)
    (j : Fin q) :
    ((lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose *ᵥ Fin.snoc α (-β))
        (finSumFinEquiv (Sum.inr j)) =
      (α ᵥ* R) j := by
  -- Expand the `j`-th lifted ray row; its last coordinate is zero, so no `β` term appears.
  simp [lifted_vertex_ray_matrix, Matrix.fromCols, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Matrix.vecMul, Fin.sum_univ_castSucc, add_comm, mul_comm]

/-- A lifted vertex row is active at `Fin.snoc α (-β)` exactly when the
corresponding listed vertex is tight for `α · x ≤ β`. -/
lemma liftedVertexRay_vertexRow_active_iff
    {n p q : ℕ}
    (V : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin q) ℝ)
    (α : Fin n → ℝ)
    (β : ℝ)
    (i : Fin p) :
    ((lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose *ᵥ Fin.snoc α (-β))
        (finSumFinEquiv (Sum.inl i)) = 0 ↔
      (α ᵥ* V) i = β := by
  -- Rewrite the lifted row evaluation to the source slack `(α V)_i - β`.
  rw [liftedVertexRay_vertexRow_eval]
  constructor <;> intro h <;> linarith

/-- A lifted ray row is active at `Fin.snoc α (-β)` exactly when the
corresponding listed ray is tight for `α · r ≤ 0`. -/
lemma liftedVertexRay_rayRow_active_iff
    {n p q : ℕ}
    (V : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin q) ℝ)
    (α : Fin n → ℝ)
    (β : ℝ)
    (j : Fin q) :
    ((lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose *ᵥ Fin.snoc α (-β))
        (finSumFinEquiv (Sum.inr j)) = 0 ↔
      (α ᵥ* R) j = 0 := by
  -- Rewrite the lifted row evaluation to the source ray inequality value.
  rw [liftedVertexRay_rayRow_eval]

/-- Every lifted vertex row has last coordinate `1`. -/
lemma liftedVertexRay_vertexRow_last
    {n p q : ℕ}
    (V : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin q) ℝ)
    (i : Fin p) :
    ((lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (finSumFinEquiv (Sum.inl i))) (Fin.last n) = 1 := by
  -- Unfold the lifted matrix only at the last coordinate of the chosen vertex row.
  simp [lifted_vertex_ray_matrix, Matrix.fromCols, Matrix.of_apply]

/-- Every lifted ray row has last coordinate `0`. -/
lemma liftedVertexRay_rayRow_last
    {n p q : ℕ}
    (V : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin q) ℝ)
    (j : Fin q) :
    ((lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (finSumFinEquiv (Sum.inr j))) (Fin.last n) = 0 := by
  -- Unfold the lifted matrix only at the last coordinate of the chosen ray row.
  simp [lifted_vertex_ray_matrix, Matrix.fromCols, Matrix.of_apply]

/-- The cone
`vertexRayDualCone V R` is exactly the homogeneous system cut out by the transposed lifted
vertex-ray matrix evaluated at `Fin.snoc α (-β)`. -/
lemma mem_vertexRayDualCone_iff_mem_lifted
    {n p q : ℕ}
    (V : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin q) ℝ)
    (α : Fin n → ℝ)
    (β : ℝ) :
    (α, β) ∈ vertexRayDualCone V R ↔
      Fin.snoc α (-β) ∈
        primal_feasible_region (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose 0 := by
  constructor
  · rintro ⟨hV, hR⟩
    -- Check the lifted homogeneous system one row family at a time.
    change (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose *ᵥ Fin.snoc α (-β) ≤ 0
    intro t
    cases hsplit : finSumFinEquiv.symm t with
    | inl i =>
        have ht : t = finSumFinEquiv (Sum.inl i) := by
          simpa using congrArg finSumFinEquiv hsplit
        rw [ht, liftedVertexRay_vertexRow_eval]
        exact sub_nonpos.mpr (hV i)
    | inr j =>
        have ht : t = finSumFinEquiv (Sum.inr j) := by
          simpa using congrArg finSumFinEquiv hsplit
        rw [ht, liftedVertexRay_rayRow_eval]
        exact hR j
  · intro hs
    -- Read the vertex and ray inequalities back from the corresponding lifted rows.
    change (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose *ᵥ Fin.snoc α (-β) ≤ 0 at hs
    refine ⟨?_, ?_⟩
    · intro i
      have hi := hs (finSumFinEquiv (Sum.inl i))
      rw [liftedVertexRay_vertexRow_eval] at hi
      exact sub_nonpos.mp hi
    · intro j
      have hj := hs (finSumFinEquiv (Sum.inr j))
      rw [liftedVertexRay_rayRow_eval] at hj
      exact hj

/-- Encode a signed pair `(α, β)` as the homogenized lifted vector
`Fin.snoc α (-β)`. -/
private abbrev signedPairToLifted
    {n : ℕ} (u : (Fin n → ℝ) × ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc u.1 (-u.2)

/-- Decode a lifted vector back to the signed pair formed by its first
`n` coordinates and the negated last coordinate. -/
private abbrev liftedToSignedPair
    {n : ℕ} (rbar : Fin (n + 1) → ℝ) : (Fin n → ℝ) × ℝ :=
  (fun i ↦ rbar i.castSucc, -rbar (Fin.last n))

/-- Decoding an encoded signed pair recovers the original pair. -/
private lemma liftedToSignedPair_signedPairToLifted
    {n : ℕ} (u : (Fin n → ℝ) × ℝ) :
    liftedToSignedPair (signedPairToLifted u) = u := by
  -- Compare the first `n` coordinates and the negated last coordinate separately.
  rcases u with ⟨α, β⟩
  refine Prod.ext ?_ ?_
  · funext i
    simp [liftedToSignedPair, signedPairToLifted]
  · simp [liftedToSignedPair, signedPairToLifted]

/-- Encoding the decoded coordinates of a lifted vector recovers that
vector. -/
private lemma signedPairToLifted_liftedToSignedPair
    {n : ℕ} (rbar : Fin (n + 1) → ℝ) :
    signedPairToLifted (liftedToSignedPair rbar) = rbar := by
  -- A function on `Fin (n + 1)` is determined by its first `n` coordinates and its last one.
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [liftedToSignedPair, signedPairToLifted]
  · intro i'
    simp [liftedToSignedPair, signedPairToLifted]

/-- Encoding commutes with addition on signed pairs. -/
private lemma signedPairToLifted_add
    {n : ℕ} (u v : (Fin n → ℝ) × ℝ) :
    signedPairToLifted (u + v) = signedPairToLifted u + signedPairToLifted v := by
  -- Check the first `n` coordinates and the last coordinate of the lifted vector separately.
  rcases u with ⟨α, β⟩
  rcases v with ⟨γ, δ⟩
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simpa [signedPairToLifted] using neg_add β δ
  · intro i'
    simp [signedPairToLifted]

/-- Encoding commutes with scalar multiplication on signed pairs. -/
private lemma signedPairToLifted_smul
    {n : ℕ} (a : ℝ) (u : (Fin n → ℝ) × ℝ) :
    signedPairToLifted (a • u) = a • signedPairToLifted u := by
  -- The sign on the last coordinate is compatible with scalar multiplication.
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [signedPairToLifted]
  · intro i'
    simp [signedPairToLifted]

/-- Encode a signed inequality pair as a homogeneous vector by appending the negative
intercept. The inverse recovers the normal and negates the final coordinate. -/
def signedPairLiftedLinearEquiv (n : ℕ) :
    ((Fin n → ℝ) × ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun := signedPairToLifted
  invFun := liftedToSignedPair
  left_inv := liftedToSignedPair_signedPairToLifted
  right_inv := signedPairToLifted_liftedToSignedPair
  map_add' := signedPairToLifted_add
  map_smul' := signedPairToLifted_smul

/-- The forward signed coordinate map appends the negative intercept to the normal. -/
theorem signedPairLiftedLinearEquiv_apply {n : ℕ} (u : (Fin n → ℝ) × ℝ) :
    signedPairLiftedLinearEquiv n u = Fin.snoc u.1 (-u.2) := by
  rfl

/-- The inverse signed coordinate map drops the last coordinate and negates it to
recover the intercept. -/
theorem signedPairLiftedLinearEquiv_symm_apply {n : ℕ} (z : Fin (n + 1) → ℝ) :
    (signedPairLiftedLinearEquiv n).symm z = (fun i ↦ z i.castSucc, -z (Fin.last n)) := by
  rfl

/-- Encoding signed pairs as lifted vectors is a linear map. -/
private def signedPairToLiftedLinearMap
    {n : ℕ} : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  (signedPairLiftedLinearEquiv n).toLinearMap

/-- The linear map of signed pairs appends the negative intercept. -/
private theorem signedPairToLiftedLinearMap_apply {n : ℕ} (u : (Fin n → ℝ) × ℝ) :
    signedPairToLiftedLinearMap u = Fin.snoc u.1 (-u.2) := by
  rfl

/-- Decoding commutes with addition of lifted vectors. -/
private lemma liftedToSignedPair_add
    {n : ℕ} (rbar sbar : Fin (n + 1) → ℝ) :
    liftedToSignedPair (rbar + sbar) = liftedToSignedPair rbar + liftedToSignedPair sbar := by
  refine Prod.ext ?_ ?_
  · funext i
    simp [liftedToSignedPair]
  · change -(rbar (Fin.last n) + sbar (Fin.last n)) = -rbar (Fin.last n) + -sbar (Fin.last n)
    ring

/-- Decoding commutes with scalar multiplication of lifted vectors. -/
private lemma liftedToSignedPair_smul
    {n : ℕ} (a : ℝ) (rbar : Fin (n + 1) → ℝ) :
    liftedToSignedPair (a • rbar) = a • liftedToSignedPair rbar := by
  refine Prod.ext ?_ ?_
  · funext i
    simp [liftedToSignedPair]
  · simp [liftedToSignedPair]

/-- Membership in the lifted homogeneous cone can be read back as
membership in the signed-pair cone. -/
lemma mem_lifted_iff_mem_vertexRayDualCone
    {n p q : ℕ}
    (V : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin q) ℝ)
    (rbar : Fin (n + 1) → ℝ) :
    rbar ∈ primal_feasible_region (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose 0 ↔
      (signedPairLiftedLinearEquiv n).symm rbar ∈ vertexRayDualCone V R := by
  let u := (signedPairLiftedLinearEquiv n).symm rbar
  have hencode : Fin.snoc u.1 (-u.2) = rbar :=
    (signedPairLiftedLinearEquiv n).apply_symm_apply rbar
  simpa only [hencode] using (mem_vertexRayDualCone_iff_mem_lifted V R u.1 u.2).symm

/-- For a full-dimensional pointed polyhedron given by its vertices and representative
extreme recession rays, the homogeneous cone of signed inequalities has zero lineality. -/
lemma liftedVertexRayDualCone_pointed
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
        ∃ j : Fin q, SameRay ℝ r (Rᵀ j)) :
    is_pointed ℝ (primal_feasible_region (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose 0) := by
  rw [is_pointed_iff_eq_zero_of_mem_linealitySpace]
  intro rbar hrbar
  let u : (Fin n → ℝ) × ℝ := liftedToSignedPair rbar
  have hu_lineal : u ∈ linealitySpace ℝ (vertexRayDualCone V R) := by
    rw [mem_linealitySpace_iff]
    intro x hx a
    have hx_lift :
        signedPairToLifted x ∈ primal_feasible_region (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose 0 := by
      change signedPairLiftedLinearEquiv n x ∈
        primal_feasible_region (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose 0
      rw [mem_lifted_iff_mem_vertexRayDualCone V R, LinearEquiv.symm_apply_apply]
      exact hx
    have hsum_lift :
        signedPairToLifted x + a • rbar ∈
          primal_feasible_region (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose 0 :=
      (mem_linealitySpace_iff.mp hrbar) hx_lift a
    have hsum_source :
        liftedToSignedPair (signedPairToLifted x + a • rbar) ∈ vertexRayDualCone V R :=
      (mem_lifted_iff_mem_vertexRayDualCone V R _).mp hsum_lift
    simpa [u, liftedToSignedPair_add, liftedToSignedPair_smul,
      liftedToSignedPair_signedPairToLifted] using hsum_source
  have hu_zero : u = 0 := by
    exact
      (is_pointed_iff_eq_zero_of_mem_linealitySpace.mp
        (vertexRayDualCone_pointed P V R hpolyhedron hfull hpointed hvertices hrays
          h_extreme_rep)) u hu_lineal
  have hrbar_eq : rbar = signedPairToLifted u := by
    simpa [u] using (signedPairToLifted_liftedToSignedPair rbar).symm
  rw [hu_zero] at hrbar_eq
  ext i
  have hi := congrArg (fun f ↦ f i) hrbar_eq
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · simpa [signedPairToLifted] using hi
  · simpa [signedPairToLifted] using hi

/-- A homogeneous matrix feasible region with zero lineality admits a pointed-cone bundle
with the same carrier. -/
private lemma matrix_polyhedral_cone_as_pointedCone
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hpointed : is_pointed ℝ (primal_feasible_region A 0)) :
    ∃ K : PointedCone ℝ (Fin n → ℝ), (K : Set (Fin n → ℝ)) = primal_feasible_region A 0 := by
  exact ⟨matrix_polyhedral_cone_pointedCone A, rfl⟩

/-- An extreme ray of the signed-pair cone yields the `n` active
linearly independent lifted rows of the lifted homogeneous system after passing to
`Fin.snoc α (-β)`. -/
lemma exists_liftedActiveRows_of_vertexRayDualExtremeRay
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
    (hExtreme : IsExtremeRayOfCone (vertexRayDualCone V R) (α, β)) :
    ∃ I : Fin n ↪ Fin (p + q),
      (∀ k : Fin n,
        ((lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose *ᵥ Fin.snoc α (-β)) (I k) = 0) ∧
        LinearIndependent ℝ
          (fun k : Fin n ↦ (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose (I k)) := by
  let A : Matrix (Fin (p + q)) (Fin (n + 1)) ℝ := (lifted_vertex_ray_matrix Vᵀ Rᵀ).transpose
  have hrbar_mem : signedPairToLifted (α, β) ∈ primal_feasible_region A 0 := by
    exact (mem_vertexRayDualCone_iff_mem_lifted V R α β).mp hExtreme.mem
  have hrbar_ne : signedPairToLifted (α, β) ≠ 0 := by
    intro hrbar_zero
    apply extremeRay_ne_zero hExtreme
    apply (signedPairLiftedLinearEquiv n).injective
    simpa only [map_zero, signedPairLiftedLinearEquiv_apply] using hrbar_zero
  have hpointed_lifted : is_pointed ℝ (primal_feasible_region A 0) := by
    simpa [A] using
      liftedVertexRayDualCone_pointed V R hpolyhedron hfull hpointed hvertices hrays h_extreme_rep
  have hlifted_not_proper :
      ¬ ProperConicCombinationOfDistinctConeRays (primal_feasible_region A 0)
        (signedPairToLifted (α, β)) := by
    have hsource_not_proper :
        ¬ ProperConicCombinationOfDistinctConeRays (vertexRayDualCone V R) (α, β) :=
      (isExtremeRayOfCone_iff_not_proper_conic_combination_of_distinct_rays
        (vertex_ray_dual_cone_as_pointedCone V R)
        (hExtreme.mem)
        (extremeRay_ne_zero hExtreme)).mp hExtreme
    intro hproper
    rcases hproper with
      ⟨rbar₁, rbar₂, hrbar₁, hrbar₂, hrbar₁_ne, hrbar₂_ne, hnot_same, μ₁, μ₂, hμ₁, hμ₂,
        hdecomp⟩
    let u₁ : (Fin n → ℝ) × ℝ := liftedToSignedPair rbar₁
    let u₂ : (Fin n → ℝ) × ℝ := liftedToSignedPair rbar₂
    have hu₁ : u₁ ∈ vertexRayDualCone V R := (mem_lifted_iff_mem_vertexRayDualCone V R _).mp hrbar₁
    have hu₂ : u₂ ∈ vertexRayDualCone V R := (mem_lifted_iff_mem_vertexRayDualCone V R _).mp hrbar₂
    have hu₁_ne : u₁ ≠ 0 := by
      intro hu₁_zero
      apply hrbar₁_ne
      calc
        rbar₁ = signedPairToLifted u₁ := by simpa [u₁] using (signedPairToLifted_liftedToSignedPair rbar₁).symm
        _ = 0 := by
              rw [hu₁_zero]
              ext i
              rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
              · simp [signedPairToLifted]
              · simp [signedPairToLifted]
    have hu₂_ne : u₂ ≠ 0 := by
      intro hu₂_zero
      apply hrbar₂_ne
      calc
        rbar₂ = signedPairToLifted u₂ := by simpa [u₂] using (signedPairToLifted_liftedToSignedPair rbar₂).symm
        _ = 0 := by
              rw [hu₂_zero]
              ext i
              rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
              · simp [signedPairToLifted]
              · simp [signedPairToLifted]
    have hu_not_same : ¬ SameRay ℝ u₁ u₂ := by
      intro hu_same
      apply hnot_same
      have hmap :
          SameRay ℝ (signedPairToLifted u₁) (signedPairToLifted u₂) :=
        SameRay.map (signedPairToLiftedLinearMap (n := n)) hu_same
      simpa [u₁, u₂, signedPairToLifted_liftedToSignedPair] using hmap
    have hsource_decomp : (α, β) = μ₁ • u₁ + μ₂ • u₂ := by
      have := congrArg liftedToSignedPair hdecomp
      simpa [u₁, u₂, liftedToSignedPair_signedPairToLifted, liftedToSignedPair_add,
        liftedToSignedPair_smul] using this
    exact hsource_not_proper
      ⟨u₁, u₂, hu₁, hu₂, hu₁_ne, hu₂_ne, hu_not_same, μ₁, μ₂, hμ₁, hμ₂, hsource_decomp⟩
  have hlifted_extreme : IsExtremeRayOfCone (primal_feasible_region A 0) (signedPairToLifted (α, β)) :=
    (isExtremeRayOfCone_iff_not_proper_conic_combination_of_distinct_rays
      (matrix_polyhedral_cone_as_pointedCone A hpointed_lifted) hrbar_mem hrbar_ne).mpr
      hlifted_not_proper
  obtain ⟨I, hI_active, hI_independent⟩ :=
    (Matrix.isExtremeRay_iff_exists_independent_active_rows A hpointed_lifted hrbar_mem
      hrbar_ne).mp hlifted_extreme
  exact ⟨I, hI_active, hI_independent⟩

end MatrixPolyhedron

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Finset.Fin

/-!
# Eigenvalue comparison on a subspace

For symmetric operators `T` and `U` on an `N`-dimensional real inner
product space, suppose the quadratic form of `T` is bounded above by
that of `U` on a subspace `S`. If `N + j ≤ dim S + i`, then the
`i`-th decreasing eigenvalue of `T` is at most the `j`-th decreasing
eigenvalue of `U`, with indices starting at zero. The dimension condition
ensures a nonzero vector in the intersection of `S` and the two spectral
subspaces used for comparison.
-/

public section

namespace LinearMap.IsSymmetric

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N : ℕ}

/-- Coordinates outside a set of orthonormal basis indices vanish on the span of that set. -/
private theorem repr_eq_zero_of_mem_span (b : OrthonormalBasis (Fin N) ℝ E)
    (s : Finset (Fin N)) {x : E}
    (hx : x ∈ Submodule.span ℝ (Set.range fun k : s => b k)) {k : Fin N} (hk : k ∉ s) :
    b.repr x k = 0 := by
  have hspan : Submodule.span ℝ (Set.range fun l : s => b l) ≤
      LinearMap.ker (innerSL ℝ (b k)).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, rfl⟩
    have hkl : k ≠ l.val := fun h => hk (h ▸ l.property)
    change ⟪b k, b l⟫_ℝ = 0
    exact b.inner_eq_zero hkl
  rw [b.repr_apply_apply]
  exact LinearMap.mem_ker.mp (hspan hx)

/-- In an orthonormal basis over the reals, the inner product is the sum of coordinate products. -/
private theorem real_inner_eq_sum_repr (b : OrthonormalBasis (Fin N) ℝ E) (x y : E) :
    ⟪x, y⟫_ℝ = ∑ k, b.repr x k * b.repr y k := by
  simpa only [b.repr_apply_apply x, b.repr_apply_apply y, real_inner_comm (b _) x]
    using (b.sum_inner_mul_inner x y).symm

variable [FiniteDimensional ℝ E]

/-- Let `T` and `U` be symmetric operators on an `N`-dimensional real inner-product
space. If the quadratic form of `T` is bounded by that of `U` on a submodule `S`
and `dim S + i ≥ N + j`, then the `i`-th decreasing eigenvalue of `T` is bounded
by the `j`-th decreasing eigenvalue of `U`. The indices start at zero. -/
theorem eigenvalues_le_of_quadraticForm_le_on_submodule
    {T U : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (hU : U.IsSymmetric)
    (hN : Module.finrank ℝ E = N) (S : Submodule ℝ E) (i j : Fin N)
    (hdim : N + j.val ≤ Module.finrank ℝ S + i.val)
    (hform : ∀ x ∈ S, ⟪x, T x⟫_ℝ ≤ ⟪x, U x⟫_ℝ) :
    hT.eigenvalues hN i ≤ hU.eigenvalues hN j := by
  let bT := hT.eigenvectorBasis hN
  let bU := hU.eigenvectorBasis hN
  let P := Submodule.span ℝ (Set.range fun k : Finset.Iic i => bT k)
  let Q := Submodule.span ℝ (Set.range fun k : Finset.Ici j => bU k)
  have hP : Module.finrank ℝ P = i.val + 1 := by
    rw [show Module.finrank ℝ P = Fintype.card (Finset.Iic i) from
      finrank_span_eq_card (bT.toBasis.linearIndependent.comp _ Subtype.val_injective)]
    rw [Fintype.card_coe, Fin.card_Iic]
  have hQ : Module.finrank ℝ Q = N - j.val := by
    rw [show Module.finrank ℝ Q = Fintype.card (Finset.Ici j) from
      finrank_span_eq_card (bU.toBasis.linearIndependent.comp _ Subtype.val_injective)]
    rw [Fintype.card_coe, Fin.card_Ici]
  -- Intersect the spectral prefix and suffix with the comparison submodule.
  have hPQ := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have hPQS := Submodule.finrank_sup_add_finrank_inf_eq (P ⊓ Q) S
  have hPQsup := (P ⊔ Q).finrank_le
  have hPQSsup := ((P ⊓ Q) ⊔ S).finrank_le
  rw [hN] at hPQsup hPQSsup
  have hj := j.isLt
  have hne : (P ⊓ Q) ⊓ S ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hPQS
    omega
  obtain ⟨x, ⟨⟨hxP, hxQ⟩, hxS⟩, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hLower : hT.eigenvalues hN i * ‖x‖ ^ 2 ≤ ⟪x, T x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq (x := x), real_inner_eq_sum_repr bT x x,
      Finset.mul_sum, real_inner_eq_sum_repr bT x (T x)]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [show bT.repr (T x) k = hT.eigenvalues hN k * bT.repr x k from
      hT.eigenvectorBasis_apply_self_apply hN x k]
    by_cases hk : k ≤ i
    · have h := mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hN hk)
        (sq_nonneg (bT.repr x k))
      simpa only [pow_two, mul_left_comm (bT.repr x k)] using h
    · have hz := repr_eq_zero_of_mem_span bT (Finset.Iic i) hxP (by simpa using hk)
      simp [hz]
  have hUpper : ⟪x, U x⟫_ℝ ≤ hU.eigenvalues hN j * ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (x := x), real_inner_eq_sum_repr bU x x,
      Finset.mul_sum, real_inner_eq_sum_repr bU x (U x)]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [show bU.repr (U x) k = hU.eigenvalues hN k * bU.repr x k from
      hU.eigenvectorBasis_apply_self_apply hN x k]
    by_cases hk : j ≤ k
    · have h := mul_le_mul_of_nonneg_right (hU.eigenvalues_antitone hN hk)
        (sq_nonneg (bU.repr x k))
      simpa only [pow_two, mul_left_comm (bU.repr x k)] using h
    · have hz := repr_eq_zero_of_mem_span bU (Finset.Ici j) hxQ (by simpa using hk)
      simp [hz]
  exact le_of_mul_le_mul_right (hLower.trans ((hform x hxS).trans hUpper))
    (sq_pos_of_pos (norm_pos_iff.mpr hx))

end LinearMap.IsSymmetric

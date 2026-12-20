/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Matrix.PrincipalMinor
import ReasLib.Analysis.Complex.HolomorphicIntegral

/-! # Products of principal minors, triangular matrices and integral weights -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

noncomputable section
open Matrix Finset

variable {n : Type} [Fintype n] (l : n → ℤ)

/-- The function m_l(g): the product over t ∈ ℤ of the principal minor of g on {i : l_i ≥ t},
each factor with t ≤ 0 divided by det g. -/
def weightMinors (g : Matrix n n ℂ) := ∏ᶠ t, principalMinor g (t ≤ l ·) / ite (t ≤ 0) g.det 1

/-- The matrix b is invertible and upper triangular for the order o: b_ij = 0 whenever o_j <
o_i. -/
def IsBorelMatrix (o : n → ℤ) (b : Matrix n n ℂ) := b.BlockTriangular o ∧ b.det ≠ 0

section

open Matrix Finset Complex ComplexConjugate Norms.L2Operator
variable {w o : n → ℤ} {x b b' : Matrix n n ℂ} {p c d} [DecidablePred p]
  (hx : x.det ≠ 0) (ho : o.Injective) (hb : IsBorelMatrix o b)

attribute [simp] GeneralLinearGroup.det_ne_zero zpow_ne_zero blockTriangular_one abs_unit_intCast

lemma neg_sum_abs_le_and_le_sum_abs (w : n → ℤ) i : -∑ j, |w j| ≤ w i ∧ w i ≤ ∑ j, |w j| := by
  grw [← abs_le, ← single_le_sum] <;> simp

lemma weightMinors_transpose : weightMinors w xᵀ = weightMinors w x := by simp [weightMinors]

lemma conj_weightMinors : conj (weightMinors w x) = weightMinors w xᴴ :=
  conjAe.map_finprod _ ▸ by simp [weightMinors, apply_ite]

include hx

lemma weightMinors_neg w : weightMinors (-w) x = weightMinors w x⁻¹ := .trans
  (by simp_all [weightMinors, jacobi_complementary_minor]; grind) (finprod_comp_equiv (.subLeft 1))

/-- If det x ≠ 0 and a ≤ w_i ≤ b for all i, with a, b integers, then m_w(x) = (det x)^a
∏_{a<t≤b} Δ_t(x), where Δ_t is the principal minor on {i : w_i ≥ t}. -/
lemma weightMinors_eq_det_zpow_mul_prod a b (h : ∀ i, a ≤ w i ∧ w i ≤ b) : weightMinors w x =
  x.det ^ a * ∏ t ∈ Ioc a b, principalMinor x (t ≤ w ·) := by rw [weightMinors,
  finprod_eq_prod_of_mulSupport_subset (s := Ioc (-|a|) (|a| ⊔ b)), prod_div_distrib,
  ← (Ioc a b).prod_sdiff, ← (Ioc (-|a|) a).prod_subset, prod_eq_pow_card, mul_div_right_comm,
  ← (Ioc (-|a|) 0).prod_subset, prod_eq_pow_card, ← zpow_natCast_sub_natCast₀ hx] <;>
  norm_num <;> grind [principalMinor_of_forall, principalMinor_of_forall_not]

lemma analyticAt_weightMinors :
  AnalyticAt ℂ (weightMinors w) x := have e := ContinuousAt.eventually_ne (by fun_prop) hx
  (analyticAt_congr (e.mono fun _ ↦ (weightMinors_eq_det_zpow_mul_prod · _ _
    (neg_sum_abs_le_and_le_sum_abs w)))).2 (analyticAt_of_eventually_differentiable (e.mono
    (by simp_rw [← prod_attach (Ioc ..), principalMinor_eq_det,
    det_apply']; fun_prop (disch := tauto))))

@[simp] lemma weightMinors_const c : weightMinors (fun _ ↦ c) x = x.det ^ c := by simp [Ioc_self,
  weightMinors_eq_det_zpow_mul_prod hx c c]

/-- For invertible x, an integer c ≥ 0 and a set p of indices with w_j ≤ w_i for i in p, j not
in p: adding c to the entries of w on p multiplies m_w(x) by the c-th power of the principal
minor on p. -/
lemma weightMinors_add_ite (hc : 0 ≤ c) (h : ∀ i j, p i → ¬p j → w j ≤ w i) :
    weightMinors (fun i ↦ w i + ite (p i) c 0) x = weightMinors w x * principalMinor x p ^ c := by
  obtain ⟨B⟩ := Finite.exists_le |w|
  obtain ⟨m, ⟨⟩⟩ := exists_minimal (insert_nonempty B (image w {i | p i}))
  rw [weightMinors_eq_det_zpow_mul_prod hx (-|B|) (B + c), weightMinors_eq_det_zpow_mul_prod hx _ B,
    mul_assoc, ← (Ioc m (m + c)).prod_sdiff, (Ioc
   ..).prod_eq_pow_card, prod_nbij' ((· ⊓ m) ⊔ (· - c)) fun t ↦ t + ite (m < t) c 0, ← zpow_natCast]
  all_goals intros; congr; simp at *; grind

lemma weightMinors_ite_eq_zpow (hc : 0 ≤ c) : weightMinors (if p · then c else 0) x =
  principalMinor x p ^ c := by simpa [*] using weightMinors_add_ite (w := fun _ ↦ 0) hx hc

@[simp] lemma weightMinors_diagonal_mul (h : ∀ i, d i ≠ 0) : weightMinors w (diagonal d * x) = (∏ i,
  d i ^ w i) * weightMinors w x := have e i := (weightMinors_eq_det_zpow_mul_prod (x := !![d i]) · _
    _ fun _ ↦ neg_sum_abs_le_and_le_sum_abs w i)
  by simp_all [weightMinors_eq_det_zpow_mul_prod _ _ _ (neg_sum_abs_le_and_le_sum_abs w),
    principalMinor_eq_det, ← diagonal_one, prod_eq_zero_iff, prod_zpow, univ.prod_comm,
    mul_zpow, ↓principalMinor_mul (x := diagonal d) (by grind [diagonal_apply])]; ring

omit hx

@[simp] lemma weightMinors_one : weightMinors w 1 = 1 := by simp [weightMinors]

@[simp] lemma weightMinors_diagonal (hd : ∀ i, d i ≠ 0) : weightMinors w (diagonal d) = ∏ i,
  d i ^ w i := by simpa using weightMinors_diagonal_mul (x := 1) (by simp) hd

include ho in
lemma det_eq_prod_diag_of_blockTriangular : b.BlockTriangular o → b.det = ∏ i,
  b i i := let := LinearOrder.lift' o ho
  det_of_isUpperTriangular

include hb

lemma IsBorelMatrix.mul : IsBorelMatrix o b' →
  IsBorelMatrix o (b * b') := by simp_all [IsBorelMatrix, hb.1.mul]

lemma IsBorelMatrix.inv : IsBorelMatrix o b⁻¹ := have := b.invertibleOfIsUnitDet hb.2.isUnit
                      by simp_all [IsBorelMatrix, blockTriangular_inv_of_blockTriangular]

include ho

lemma IsBorelMatrix.diag_ne_zero i :
  b i i ≠ 0 := by grind [det_eq_prod_diag_of_blockTriangular, prod_eq_zero_iff, IsBorelMatrix]

lemma IsBorelMatrix.mul_apply_diag (hc : IsBorelMatrix o b') i : (b * b') i i = b i i * b' i i :=
  Fintype.sum_eq_single i (by grind [IsBorelMatrix, BlockTriangular])

lemma IsBorelMatrix.inv_apply_diag i : b⁻¹ i i =
  (b i i)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← hb.inv.mul_apply_diag, *, hb.2])

end

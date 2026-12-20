/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Tactic.Module

/-! # Descent of characteristic polynomial coefficients -/

public section

set_option maxHeartbeats 1200000

/-!
The integrality consequence of Amitsur's formula passes from a spanning set
to the entire algebra by computing modulo a power of the polynomial variable.

Source: S. A. Amitsur, On the characteristic polynomial of a sum of matrices, Linear and Multilinear
Algebra 8 (1980), no. 3, 177-182; G. Chenevier, The p-adic analytic space of pseudocharacters, 2014,
(1.5).
-/

open Polynomial AdjoinRoot Fintype Matrix Submodule Function
open scoped TensorProduct

variable {B A n Λ} [CommRing B] [CommRing A] [Fintype n] [DecidableEq n] [Algebra B A] [Ring Λ] [Algebra B Λ]

lemma Matrix.exists_adjugate_of_charpoly_mem (ρ : Λ →ₐ[B] Matrix n n A)
    (c : ∀ w k, (ρ w).charpoly.coeff k ∈ (algebraMap B A).range) w :
    ∃ v F, (ρ w).det = algebraMap B A F ∧ ρ (v * w) = ρ (F • 1) ∧ ρ w * ρ v = F • 1 := by
  have ⟨Q, hQ⟩ := (lifts_iff_coeff_lifts _).2 (c (-w))
  have := Q.divX_mul_X_add ▸ hQ ▸ And.intro (aeval_self_charpoly _) (eval_charpoly _ 0)
  have := congr(aeval (-ρ w) $Q.divX.X_mul)
  use Q.divX.aeval (-w), Q.coeff 0
  simp_all [← aeval_algHom_apply, neg_add_eq_zero, Algebra.algebraMap_eq_smul_one]

/-- From Amitsur's formula: let ρ be a B-algebra map from Λ to square matrices over a commutative
B-algebra A. If Λ is spanned over B by elements s with char ρ(s) defined over the image of
B, then every ρ(w) has this property.

Known result: Amitsur's formula for the characteristic polynomial of a sum (integrality
consequence). -/
lemma Matrix.amitsur_charpoly_mem_of_span (ρ : Λ →ₐ[B] Matrix n n A) (hρ :
  span B {s | ∀ k, (ρ s).charpoly.coeff k
  ∈ (algebraMap B A).range} = ⊤) w k : (ρ w).charpoly.coeff k ∈ (algebraMap B A).range := by
  let e := revAt (ρ w).charpoly.natDegree k + 1
  let R := (aeval (R := B) (root (@X A _ ^ e))).range
  let t : R := ⟨_, X, rfl⟩
  let f := ((ofAlgHom B (X ^ e)).mapMatrix.comp ρ).liftEquiv B R _ _
  have H s (c : R) : (1 - c • f (1 ⊗ₜ s)).det = (ρ s).charpoly.reverse.aeval c.1 := by simp [f,
    reverse_charpoly, charpolyRev, AlgHom.map_det, R.smul_def, map_sub, Matrix.map_smul', comp_def]
  cases (Nat.decreasingInduction (fun j _ Q γ ↦ closure_induction (x := γ) (by simp) (by simp_all
    [← add_assoc, -map_add]) (fun c x ⟨s, hs, e⟩ β h ↦ let ⟨_, b⟩ := (lifts_iff_coeff_lifts _).2 hs
    sub_add_cancel (β + _) _ ▸ Q (β * c • x) _ (by
    convert (det_mul ..).symm.subst (mul_mem h ((H s (t ^ j.succ * c)).substr
      (by simp [reverse, ← b, reflect_map, -MulMemClass.coe_mul])))
    simp [← e, mul_sub, sub_mul]; module)) ((hρ ▸ baseChange_span R _ :).le
    (by simp))) (by simp [R.smul_def, t, ← mk_X, ← map_pow]) e.zero_le : ∀ γ β,
    (1 - t • f β).det ∈ R → (1 - t • f (β + t ^ 0 • γ)).det ∈ R) (1 ⊗ₜ w) 0 (by simp)
  simp_all [aeval_eq_of_algebra, t, X_pow_dvd_iff, coeff_reverse]
  grind [revAt_invol]

/-- For an n × n matrix M over a commutative ring and a scalar a, the coefficient of X^k in the
characteristic polynomial of aM is a^(n−k) times that for M, with n − k truncated at 0. -/
lemma Matrix.charpoly_smul_coeff a (M : Matrix n n A) k :
    (a • M).charpoly.coeff k = a ^ (card n - k) * M.charpoly.coeff k := by
  by_cases! h : card n < k
  nontriviality; simp [*, coeff_eq_zero_of_natDegree_lt]
  rw [← Nat.sub_sub_self h]
  simp [charpoly_coeff_eq_sum_minors, Finset.mul_sum, submatrix_smul]
  grind [Finset.sum_congr]

end

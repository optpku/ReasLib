/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Mathlib.Tactic.Ring
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Algebra.Operations
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.LinearCombination

/-! # Schur polynomials in the coefficients of a monic polynomial -/

@[expose] public noncomputable section

open Finset Matrix Polynomial Fin Lagrange

namespace Polynomial

variable {a : ℕ} [DecidableEq (Fin a)] (l : Fin a → ℕ) {R S : Type*} [CommRing R] [CommRing S] (r : Fin a → R)
  (s : Multiset R)

/-- For l in ℕ^a, the determinant of the coefficients of the X^(l j) modulo the generic monic
polynomial of degree a: an integer polynomial in the generic coefficients. -/
noncomputable def genericSchur := (of fun k j ↦ (X ^ l j %ₘ freeMonic ℤ a).coeff k.1).det

/-- The ring homomorphism from integer polynomials in a variables to R sending the i-th variable
to the coefficient of X^i in ∏ (X − r), r running over the multiset s. -/
noncomputable def rootCoeffEval := MvPolynomial.aeval (R := ℤ) fun i : Fin a ↦
  (s.map (X - C ·)).prod.coeff i

omit [DecidableEq (Fin a)] in
lemma rootCoeffEval_map (f : R →+* S) q : @rootCoeffEval a _ _ (s.map f) q = f (rootCoeffEval s
  q) := by simp [rootCoeffEval, ← coeff_map, Polynomial.map_multiset_prod, RingHom.eq_intCast']; rfl

lemma rootCoeffEval_genericSchur_mul_det [IsDomain R] :
  rootCoeffEval (univ.1.map r) (genericSchur l) * (vandermonde r).det = (of (r · ^ l ·)).det := by
  erw [mul_comm, rootCoeffEval, AlgHom.map_det, ← det_mul]; rcongr i
  simpa [mul_comm, -univ_val_map, eval₂_finsetSum] using! (sum_modByMonic_coeff
    (monic_freeMonic ..) (degree_freeMonic ℤ a).le ▸ eval₂_modByMonic_eq_self_of_root
    ((eval₂_eq_eval_map _).trans (congr($((MvPolynomial.mapEquivMonic ..).4 (.mk _ nodal_monic
    (by simp))).1.eval (r i)).trans (eval_nodal_at_node (mem_univ i)))) (p := X ^ _) :)

end Polynomial

open Submodule Multiset Set SetLike Fintype

variable {a : ℕ} {ι S K R : Type*} [Fintype ι] [Fintype S] [Field K] [CommRing R] [Algebra K R]

/-- For distinct r₁, …, r_a in a field, ∑ᵢ ∏_{k ≠ i} (X rᵢ − r_k)/(rᵢ − r_k) · s_l(r₁, …, X rᵢ, …,
r_a) = s_l(r) · ∑ⱼ X^(l j), where s_l(r) = `rootCoeffEval` r (`genericSchur l`). -/
lemma sum_lagrange_smul_rootCoeffEval [d : DecidableEq (Fin a)]
    (l : Fin a → ℕ) (r : Fin a ↪ K) : ∑ i, aeval (X * C (r i))
  (Lagrange.basis univ r i) • rootCoeffEval (univ.1.map fun k ↦ ite (k = i) X 1 * C (r k))
  (genericSchur l) = C (rootCoeffEval (univ.1.map r) (genericSchur l)) * ∑ j, X ^ l j := by
  obtain rfl : d = instDecidableEqFin a := Subsingleton.elim ..
  erw [← rootCoeffEval_map, Multiset.map_map, ← mul_left_inj' (det_vandermonde_ne_zero_iff.2
    (C_injective.comp r.2)), mul_right_comm, (rootCoeffEval_genericSchur_mul_det (a := a)), sum_mul]
  simp_rw [smul_mul_assoc, ← mul_smul_comm]
  refine .trans (sum_congr _ _ fun i ↦ (congrArg _ ?_).trans (rootCoeffEval_genericSchur_mul_det (a := a)
    ..)) (by simp [← Equiv.eq_symm_apply, det_apply', sum_comm, ← mul_sum, sum_mul,
    -ite_mul, mul_assoc, prod_mul_distrib, X_pow_mul, mul_pow, Equiv.sum_comp _ (X ^ l ·)])
  rw [← det_updateRow_sum _ i fun _ ↦ aeval _ _]
  congr with k j; have := congr(aeval (X * C (r i)) $(eq_interpolate r.2.injOn
    (by simp : degree (X ^ ↑j) < #univ))); by_cases k = i <;> simp_all [mul_comm (_ ^ _)]

open MvPolynomial Finsupp
open scoped Pointwise

set_option maxHeartbeats 1600000 in
/-- Let the functions c(i, σ) be algebraically independent, |ι| ≥ total degree of q σ, and each
multiset x j σ have a elements. A linear form killing the families j ↦ ∏_{i,σ} ∏_{t ∈ x j σ}
(1 − c(i, σ)(α) t) for all α kills j ↦ ∏_σ rootCoeffEval(x j σ)(q σ). -/
lemma map_prod_rootCoeffEval_eq_zero {A} {q : S → MvPolynomial (Fin a) ℤ} (hι : ∀ σ,
  (q σ).totalDegree ≤
  card ι) {c : ι × S → A → K} (hc : AlgebraicIndependent K c) {J} {x : J → S → _} (hx : ∀ j σ,
  (x j σ).card = a) (L : _ →ₗ[K] K) (h : ∀ α, L (fun j ↦ ∏ i, ∏ σ, ((x j σ).map (1 - algebraMap
  K R (c (i, σ) α) * ·)).prod) = 0) : L (fun j ↦ ∏ σ, rootCoeffEval (x j σ) (q σ)) = 0 := by
  classical
  let e σ (k : Fin a.succ) j := (-1) ^ k.1 * (x j σ).esymm k
  rw [← prod_fn]; refine (show ∏ σ, ∏ _ : ι, span K (.range (e σ)) ≤ L.ker by
    simp [↓← prod_prod_type_right', prod_span, span_le, ← image_fintype_prod_pi, ← range_piMap, Set.range_subset_iff]
    exact linearIndependent_iff.1 (((basisMonomials _ K).linearIndependent.map_injOn
      (MvPolynomial.aeval c).toLinearMap hc.injOn).comp _ (equivFunOnFinite.4.injective.comp
      Fin.val_injective.comp_left)) _ (by
      simpa [funext_iff, ↓← prod_prod_type', prod_univ_sum, prod_smul, ← sum_fn, mul_comm,
        e, ↓← Algebra.smul_def, ← Pi.smul_def, prod_fn, aeval_eq_eval₂Hom,
        fun j σ (c : K) ↦ by simpa [eval_multiset_prod, sum_range, eval_finsetSum, hx,
        ← pow_smul_esymm] using congr($(((x j σ).map (c • ·)).prod_X_sub_X_eq_sum_esymm).eval 1)]
        using h)) (prod_hom_rel ⟨1, by simp⟩ fun σ _ _ ↦ mul_mem_mul ?_)
  simp [rootCoeffEval, aeval_eq_eval₂Hom, eval₂_eq', ← sum_fn, ← zsmul_eq_mul]
  refine sum_mem fun d h ↦ zsmul_mem (IsConcreteLE.le_iff.1 (pow_le_pow_right' (one_le.2 (subset_span
    (.intro 0 (by ext; simp [e, Multiset.esymm])))) ((le_totalDegree h).trans (hι σ))) ?_) _
  simpa [sum_fintype, prod_fn, prod_X_sub_C_coeff, *, e] using prod_pow_mem_graded (span K
    (.range (e σ)) ^ · :) 1 (e σ ·.castSucc.rev) d (by simp [mem_span_of_mem])

end

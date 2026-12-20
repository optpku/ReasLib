/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Polynomial.Bernstein
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# Shape preservation by Bernstein polynomials

Increasing Bernstein coefficients give an increasing polynomial on the unit
interval. Applying this to samples of a continuous function preserves the
order constraint at every stage of the uniform approximation.
-/

public section

open Set Finset Filter
open scoped Polynomial unitInterval

/-- The two by two minors of the Bernstein kernel are nonnegative.
Factoring the common powers also covers both endpoints and degree zero. -/
theorem bernstein.mul_le_mul {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j)
    {x y : I} (hxy : x ≤ y) :
    bernstein n i y * bernstein n j x ≤ bernstein n i x * bernstein n j y := by
  have h : i.val ≤ j.val := hij
  have hx : 0 ≤ (x : ℝ) := x.2.1
  have hy : 0 ≤ (y : ℝ) := y.2.1
  have hx' := sub_nonneg.mpr x.2.2
  have hy' := sub_nonneg.mpr y.2.2
  have hpow := pow_le_pow_left₀ (mul_nonneg hx hy')
    (show (x : ℝ) * (1 - y) ≤ (y : ℝ) * (1 - x) by linarith [show (x : ℝ) ≤ y from hxy])
    (j.val - i.val)
  let C : ℝ := (n.choose i : ℝ) * n.choose j * ((x : ℝ) * y) ^ i.val *
    ((1 - (x : ℝ)) * (1 - (y : ℝ))) ^ (n - j.val)
  have hC : 0 ≤ C := by unfold C; positivity
  have hj (t : ℝ) : t ^ j.val = t ^ i.val * t ^ (j.val - i.val) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  have hi (t : ℝ) : t ^ (n - i.val) = t ^ (n - j.val) * t ^ (j.val - i.val) := by
    rw [← pow_add, Nat.sub_add_sub_cancel j.is_le h]
  simp only [bernstein_apply]
  rw [hj (x : ℝ), hj (y : ℝ), hi (1 - (x : ℝ)), hi (1 - (y : ℝ))]
  convert mul_le_mul_of_nonneg_left hpow hC using 1 <;> unfold C <;> simp only [mul_pow] <;> ring

/-- Monotone likelihood ratios compare expectations of monotone observables.
The cross-product formulation allows zero weights. -/
theorem Finset.sum_mul_le_of_cross_mul {ι : Type*} [LinearOrder ι]
    (s : Finset ι) {p q f : ι → ℝ} (hp : ∑ i ∈ s, p i = 1) (hq : ∑ i ∈ s, q i = 1)
    (h : ∀ i j, i ≤ j → q i * p j ≤ p i * q j) (hf : Monotone f) :
    ∑ i ∈ s, f i * p i ≤ ∑ i ∈ s, f i * q i := by
  have hsum : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (p i * q j - q i * p j) * (f j - f i) := by
    refine sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ ?_
    rcases le_total i j with hij | hji
    · exact mul_nonneg (sub_nonneg.mpr (h _ _ hij)) (sub_nonneg.mpr (hf hij))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by simpa [mul_comm] using h j i hji))
        (sub_nonpos.mpr (hf hji))
  simp only [mul_sub, sub_mul, sum_sub_distrib] at hsum
  have aux (u v : ι → ℝ) :
      ∑ i ∈ s, ∑ j ∈ s, u i * v j * f j =
        (∑ i ∈ s, u i) * ∑ j ∈ s, f j * v j := by
    rw [sum_mul]
    simp only [mul_sum, mul_comm, mul_left_comm]
  rw [aux, aux, hp, hq] at hsum
  simp only [← sum_mul, ← mul_sum, hq, hp, mul_one, one_mul, mul_comm] at hsum
  simp only [mul_comm]
  linarith

theorem Polynomial.monotoneOn_eval_bernsteinExpansion {n : ℕ} {c : Fin (n + 1) → ℝ}
    (hc : Monotone c) : MonotoneOn (bernsteinExpansion n c).eval I := by
  intro x hx y hy hxy
  refine le_trans (le_of_eq (eval_bernsteinExpansion n c ⟨x, hx⟩))
    (le_trans ?_ (le_of_eq (eval_bernsteinExpansion n c ⟨y, hy⟩).symm))
  exact sum_mul_le_of_cross_mul univ (bernstein.probability _ _) (bernstein.probability _ _)
    (fun _ _ hij ↦ bernstein.mul_le_mul hij hxy) hc

theorem Polynomial.eval_bernsteinExpansion_sample (n : ℕ) (f : C(I, ℝ)) (x : I) :
    (bernsteinExpansion n (fun k ↦ f (bernstein.z k))).eval (x : ℝ) =
      bernsteinApproximation n f x := by
  simp only [eval_bernsteinExpansion, bernsteinApproximation.apply, smul_eq_mul, mul_comm]

theorem Monotone.bernsteinApproximation {f : C(I, ℝ)} (hf : Monotone f) (n : ℕ) :
    Monotone (_root_.bernsteinApproximation n f) := by
  intro x y hxy
  rw [← Polynomial.eval_bernsteinExpansion_sample, ← Polynomial.eval_bernsteinExpansion_sample]
  refine Polynomial.monotoneOn_eval_bernsteinExpansion (fun i j hij ↦ hf ?_) x.2 y.2 hxy
  exact Subtype.mk_le_mk.mpr (div_le_div_of_nonneg_right (by exact_mod_cast
    (show i.val ≤ j.val from hij)) (Nat.cast_nonneg _))

/-- Uniform approximation on a nondegenerate compact interval by polynomials
whose restrictions are monotone. -/
theorem MonotoneOn.exists_polynomial_abs_sub_lt {a b : ℝ} {g : ℝ → ℝ}
    (hg : MonotoneOn g (Icc a b)) (hc : ContinuousOn g (Icc a b)) (hab : a < b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ[X], MonotoneOn p.eval (Icc a b) ∧ ∀ x ∈ Icc a b, |g x - p.eval x| < ε := by
  have hd := sub_pos.mpr hab
  let u (t : I) := a + (b - a) * (t : ℝ)
  have hu (t : I) : u t ∈ Icc a b :=
    ⟨le_add_of_nonneg_right (mul_nonneg hd.le t.2.1),
      by unfold u; linarith [mul_le_mul_of_nonneg_left t.2.2 hd.le]⟩
  let f : C(I, ℝ) := ⟨g ∘ u, hc.comp_continuous (by unfold u; fun_prop) hu⟩
  have hf : Monotone f := fun s t hst ↦ hg (hu s) (hu t)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hst hd.le))
  obtain ⟨n, hn⟩ := ((bernsteinApproximation.tendsto_norm_sub_zero f).eventually
    (gt_mem_nhds hε)).exists
  let v (x : ℝ) (hx : x ∈ Icc a b) : I := ⟨(x - a) / (b - a),
    div_nonneg (sub_nonneg.mpr hx.1) hd.le, (div_le_one hd).mpr (sub_le_sub_right hx.2 _)⟩
  let p := (Polynomial.bernsteinExpansion n (fun k ↦ f (bernstein.z k))).comp
    ((Polynomial.X - Polynomial.C a) * Polynomial.C (b - a)⁻¹)
  have hp (x : ℝ) (hx : x ∈ Icc a b) : p.eval x = bernsteinApproximation n f (v x hx) := by
    rw [← Polynomial.eval_bernsteinExpansion_sample]
    simp [p, v, Polynomial.eval_comp, div_eq_mul_inv]
  refine ⟨p, fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp only
    rw [hp x hx, hp y hy]
    exact hf.bernsteinApproximation n (Subtype.mk_le_mk.mpr
      (div_le_div_of_nonneg_right (sub_le_sub_right hxy a) hd.le))
  · have huv : f (v x hx) = g x := by
      change g (a + (b - a) * ((x - a) / (b - a))) = g x
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
    rw [hp x hx, abs_sub_comm, ← huv]
    exact (ContinuousMap.norm_coe_le_norm (bernsteinApproximation n f - f) (v x hx)).trans_lt hn

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Scalar.Table
public import ReasLib.Optimization.Oracle.ValueLowerBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An all-accuracy logarithmic lower bound in dimension one

We can place a translated interval of length `R` in either half of the box.
After the first query its answer is fixed by an exterior affine tail. The
script for the remaining queries is unrestricted. The construction also
applies to algorithms that query points outside the feasible box.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary

namespace Scalar

variable {R M ε : ℝ} {n : ℕ}

theorem rate_pos : 0 < rate := by norm_num [rate]

theorem rate_ge : 1 ≤ rate * Real.exp 1 := by
  unfold rate
  linarith only [Real.exp_one_gt_d9]

private theorem interval (hR : 0 < R) (hM : 0 < M) (a : ℝ) (p : Script n) :
    ∃ (f : ℝ → ℝ) (z : ℝ), ConvexOn ℝ Set.univ f ∧
      (∀ x y, f x - f y ≤ M * |x-y|) ∧ z ∈ Set.Icc a (a+R) ∧
      (∀ x, x ≤ a ∨ a+R ≤ x →
        f x = M*R/12 * interior.base (12*(x-a)/R-7)) ∧
      f z + M*R/12 * rate^n ≤ f (p.run f) := by
  let q := fun x => 12*(x-a)/R-7
  let b := M*R/12
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨g,w,hg,hw,hgap⟩ := interior_hard n (p.map q (fun _ y => b*y))
  let f := fun x => b*g (q x)
  let z := a+R*(w+7)/12
  have hqz : q z = w := by unfold q z; field_simp; ring
  have hcw : -7 ≤ w ∧ w ≤ 5 := hw
  refine ⟨f,z,⟨convex_univ,?_⟩,?_,⟨?_,?_⟩,?_,?_⟩
  · intro x _ y _ u v hu hv huv
    have he : q (u • x + v • y) = u • q x + v • q y := by
      simp only [q,smul_eq_mul]
      field_simp
      linear_combination (12*a+7*R) * huv
    have h := hg.convex.2 (Set.mem_univ (q x)) (Set.mem_univ (q y)) hu hv huv
    unfold f
    rw [he]
    simp only [smul_eq_mul] at h ⊢
    linarith only [mul_le_mul_of_nonneg_left h hb.le]
  · intro x y
    have hd : g (q x) - g (q y) ≤ |q x-q y| := by
      rcases le_total (q x) (q y) with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        linarith only [(hg.slopes _ _ h).1]
      · have hh := (hg.slopes _ _ h).2
        rw [abs_of_nonneg (sub_nonneg.mpr h)]
        simpa [interior] using hh
    unfold f
    rw [← mul_sub]
    apply (mul_le_mul_of_nonneg_left hd hb.le).trans_eq
    rw [show q x-q y = (12/R)*(x-y) by unfold q; ring, abs_mul, abs_of_pos
      (show (0:ℝ) < 12 / R by positivity)]
    unfold b
    field_simp
  · unfold z
    nlinarith only [mul_nonneg hR.le (show 0 ≤ w+7 by linarith only [hcw.1])]
  · unfold z
    linarith only [mul_le_mul_of_nonneg_left hcw.2 hR.le]
  · intro x hx
    unfold f
    rw [hg.outside]
    change q x ≤ -7 ∨ 5 ≤ q x
    unfold q
    rcases hx with h|h
    · left
      linarith only [div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 12 by norm_num)
          (sub_nonpos.mpr h)) hR.le]
    · right
      have hd : 12 ≤ 12*(x-a)/R := (le_div_iff₀ hR).mpr (by linarith)
      linarith
  · rw [Script.run_map] at hgap
    change b*g (q z) + b*rate^n ≤ b*g (q (p.run f))
    rw [hqz, ← mul_add]
    exact mul_le_mul_of_nonneg_left hgap hb.le

theorem hard_script (hR : 0 < R) (hM : 0 < M) (p : Script (n+1)) :
    ∃ (f : ℝ → ℝ) (z : ℝ), ConvexOn ℝ Set.univ f ∧
      (∀ x y, f x - f y ≤ M * |x-y|) ∧ |z| ≤ R ∧
      f z + M*R/12 * rate^n ≤ f (p.run f) := by
  cases p with
  | ask x p =>
    obtain ⟨a,ha,hb,hx⟩ : ∃ a, -R ≤ a ∧ a ≤ 0 ∧ (x ≤ a ∨ a+R ≤ x) := by
      rcases le_total x 0 with h|h
      · exact ⟨0,by linarith,le_rfl,Or.inl h⟩
      · exact ⟨-R,le_rfl,by linarith,Or.inr (by linarith)⟩
    obtain ⟨f,z,hc,hl,hz,hout,h⟩ := interval hR hM a
      (p (M*R/12 * interior.base (12*(x-a)/R-7)))
    refine ⟨f,z,hc,hl,abs_le.mpr ⟨ha.trans hz.1, by linarith only [hb,hz.2]⟩,?_⟩
    rw [Script.run, hout x hx]
    exact h

theorem log_bound (hR : 0 < R) (hM : 0 < M) (he : 0 < ε)
    (h : M*R/12 * rate^n ≤ ε) :
    Real.log (2*M*R/(9*ε)) ≤ (n:ℝ)+1 := by
  have hrate : 1 ≤ rate^n * Real.exp n := by
    have hh := one_le_pow₀ rate_ge (n := n)
    rwa [mul_pow, ← Real.exp_nat_mul, mul_one] at hh
  have hnum : 2*M*R ≤ 9*(M*R/12)*Real.exp 1 := by
    have h8 : (8:ℝ)/3 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left h8 (mul_pos hM hR).le]
  rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ (by positivity), Real.exp_add]
  calc
    _ ≤ 9*(M*R/12)*Real.exp 1 := hnum
    _ ≤ 9*(M*R/12)*Real.exp 1 * (rate^n * Real.exp n) :=
      le_mul_of_one_le_right (by positivity) hrate
    _ = Real.exp n * Real.exp 1 * (9*(M*R/12 * rate^n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num))
      (by positivity)

end Scalar

namespace Protocol

open Scalar

variable {ι S : Type*} (p : Protocol ι S) (i : ι)

private def script : (n : ℕ) → S → Script n
  | 0, a => .answer (p.output a i)
  | n+1, a => .ask (p.query a i) fun y => script n (p.advance a y)

private theorem script_run (f : ℝ → ℝ) (n k : ℕ) :
    let g := fun x : EuclideanSpace ℝ ι => f (x i)
    (script p i n (p.run g k)).run f = p.output (p.run g (k+n)) i := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    intro g
    rw [script, Script.run]
    change (script p i n (p.run g (k+1))).run f = _
    rw [ih, show k+1+n = k+(n+1) by omega]

include i in
/-- A scalar difficult instance for an arbitrary protocol on one or more
coordinates. Only coordinate `i` is used in the objective. -/
theorem scalar_instance {M R : ℝ} (hM : 0 < M) (hR : 0 < R) (n : ℕ) :
    ∃ (f : EuclideanSpace ℝ ι → ℝ) (z : EuclideanSpace ℝ ι),
      ConvexOn ℝ Set.univ f ∧ Controlled f M ∧ (∀ j, |z j| ≤ R) ∧
      f z + M*R/12 * rate^n ≤ f (p.output (p.run f (n+1))) := by
  obtain ⟨f,z,hc,hl,hz,h⟩ := hard_script hR hM (script p i (n+1) p.initial)
  let g := fun x : EuclideanSpace ℝ ι => f (x i)
  refine ⟨g, WithLp.toLp 2 (fun _ => z), ⟨convex_univ,?_⟩,?_,fun _ => hz,?_⟩
  · intro x _ y _ a b ha hb hab
    exact hc.2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) ha hb hab
  · intro x y d _ hd
    exact (hl (x i) (y i)).trans (mul_le_mul_of_nonneg_left (hd i) hM.le)
  · have he := script_run p i f (n+1) 0
    rw [Nat.zero_add] at he
    change (script p i (n+1) p.initial).run f = p.output (p.run g (n+1)) i at he
    rw [he] at h
    exact h

end Protocol

end ValueAdversary

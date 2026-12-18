/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Deferred.Finish
public import ReasLib.Optimization.Oracle.Orthogonal.Dimension
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact values at four queries per dimension
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Deferred

variable {ι : Type*} {R : ℝ}
local notation "V" => EuclideanSpace ℝ ι

open Orthogonal

variable [Fintype ι] {S : Type*} {M ε : ℝ} {T : ℕ}

private def resize (p : Protocol ι S) (a c : ℝ) : Protocol ι S where
  initial := p.initial
  query s := a • p.query s
  advance s v := p.advance s (c*v)
  output s := a • p.output s

omit [Fintype ι] in
private theorem resize_run (p : Protocol ι S) (a c : ℝ) (f : V → ℝ) (j : ℕ) :
    (resize p a c).run f j = p.run (fun x => c * f (a • x)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Protocol.run, Protocol.run, ih]
    rfl

omit [Fintype ι] in
/-- Scale a unit Lipschitz example in the coordinate maximum norm. -/
theorem price (p : Protocol ι S) (hr : 0 < R) (hm : 0 < M)
    {U : ℝ} (hu : 0 < U) (h : Accurate p R M ε T)
    (hard : ∀ q : Protocol ι S, ∃ (f : V → ℝ) (z : V),
      ConvexOn ℝ Set.univ f ∧ Controlled f 1 ∧ (∀ x, 0 ≤ f x) ∧
      (∀ i, |z i| ≤ U) ∧ f z = 0 ∧ 1 ≤ f (q.output (q.run f T))) :
    M * R ≤ U * ε := by
  let a := U / R
  let c := M / a
  have ha : 0 < a := by unfold a; positivity
  have hpos : 0 < c := by unfold c; positivity
  obtain ⟨f,z,hcv,hlip,_,hsp,hl,hy⟩ := hard (resize p a c)
  let F : V → ℝ := fun x => c * f (a • x)
  have cv : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ r t h₁ h₂ hrt
    have he := hcv.2 (Set.mem_univ (a • x)) (Set.mem_univ (a • y)) h₁ h₂ hrt
    simp only [F, smul_add, smul_comm a r, smul_comm a t, smul_eq_mul] at he ⊢
    linarith only [mul_le_mul_of_nonneg_left he hpos.le]
  have ctrl : Controlled F M := by
    intro x y v hv hxy
    have hh := hlip (a • x) (a • y) (a*v) (by positivity) (fun i => by
      rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
        abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left (hxy i) ha.le)
    unfold F
    rw [← mul_sub]
    refine (mul_le_mul_of_nonneg_left hh hpos.le).trans_eq ?_
    unfold c; field_simp
  have hz' (i : ι) : |(a⁻¹ • z) i| ≤ R := by
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr ha)]
    refine (mul_le_mul_of_nonneg_left (hsp i) (by positivity : 0 ≤ a⁻¹)).trans_eq ?_
    unfold a; field_simp
  have hs := h F _ cv ctrl hz'
  rw [resize_run] at hy
  change 1 ≤ f (a • p.output (p.run F T)) at hy
  change c * f (a • p.output (p.run F T)) ≤ c * f (a • a⁻¹ • z) + ε at hs
  rw [smul_inv_smul₀ ha.ne', hl] at hs
  have hc : c ≤ ε := by linarith only [hs, mul_le_mul_of_nonneg_left hy hpos.le]
  unfold c a at hc
  field_simp at hc
  linarith only [hc]

theorem price_four (p : Protocol ι S) (hr : 0 < R) (hm : 0 < M)
    (hn : 0 < Fintype.card ι) (h : Accurate p R M ε (4 * Fintype.card ι)) :
    M * R ≤ 425 * ε :=
  price p hr hm (by norm_num) h (fun q => four q hn)

/-- A unit logarithmic coefficient through and including the query
count 4n. No assumption on the precision is needed for the truncated bound. -/
theorem four_limit (p : Protocol ι S) (hr : 0 < R) (hm : 0 < M)
    (he : 0 < ε) (h : Accurate p R M ε T) :
    min ((4 * Fintype.card ι + 1 : ℕ) : ℝ)
      ((Fintype.card ι : ℝ) * Real.log (M*R/(8*ε))) ≤ T := by
  by_cases ht : 4 * Fintype.card ι < T
  · apply min_le_of_left_le; exact_mod_cast (show 4*Fintype.card ι+1 ≤ T by omega)
  apply min_le_of_right_le
  by_cases hn : Fintype.card ι = 0
  · simp [hn]
  rcases (le_of_not_gt ht).eq_or_lt with hh | hh
  · subst T
    have hp := price_four p hr hm (Nat.pos_of_ne_zero hn) h
    have hlog : Real.log (M*R/(8*ε)) ≤ 4 := by
      rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ (by positivity)]
      have hx : 425 ≤ 8 * Real.exp 4 := by
        have hv := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71)
          (show 2.71 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 4
        rw [← Real.exp_nat_mul] at hv
        norm_num at hv
        linarith
      linarith only [hp, mul_le_mul_of_nonneg_right hx he.le]
    push_cast
    rw [mul_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  have hx := Accurate.quadratic p hr hm he h
  rcases le_total (Real.log (M*R/(8*ε))) (max 4 (0.42*(Fintype.card ι:ℝ))) with hv|hv
  · rwa [min_eq_right hv] at hx
  rw [min_eq_left hv] at hx
  have h₄ : (T:ℝ) < 4 * Fintype.card ι := by exact_mod_cast hh
  linarith only [hx,h₄,mul_le_mul_of_nonneg_left
    (le_max_left (4:ℝ) (0.42 * (Fintype.card ι:ℝ))) (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))]

end ValueAdversary.Deferred

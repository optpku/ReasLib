/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.Curvature
import ReasLib.Analysis.Calculus.DerivativeSign
import ReasLib.Analysis.Calculus.Gradient.LineDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A strict trial for the second-order Armijo rule

Along the arc `x + a • s + a^2 • d` the first-order test handles a gradient
descent direction. When the first component vanishes at a critical point,
use the second derivative along a line and replace the line parameter by `a^2`.
-/

public section

namespace Goldfarb

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {x s d : E} {ρ : ℝ}

private lemma strict_first (hf : ContDiffAt ℝ 2 f x) (hρ : ρ < 1)
    (hs : inner ℝ s (gradient f x) < 0) (d : E) :
    ∃ δ > 0, ∀ a : ℝ, 0 < a → a < δ →
      f (x + a • s + a^2 • d) - f x <
        ρ * (a * inner ℝ s (gradient f x) + 1/2 * a^4 * hessianQuadraticAt f x d) := by
  let P := fun a : ℝ => x + a • s + a^2 • d
  let m := inner ℝ s (gradient f x)
  let q := hessianQuadraticAt f x d
  have hP : HasDerivAt P s 0 := by
    have ht := hasDerivAt_id' (0 : ℝ)
    simpa [P] using! ((ht.smul_const s).const_add x).add ((ht.pow 2).smul_const d)
  have hx : P 0 = x := by simp [P]
  have hF : HasDerivAt (fun a => f (P a)) m 0 := by
    have hd : DifferentiableAt ℝ f (P 0) := hx.symm ▸ hf.differentiableAt (by norm_num)
    have h := HasFDerivAt.comp_hasDerivAt 0 hd.hasGradientAt.hasFDerivAt hP
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, hx,
      real_inner_comm (gradient f x) s, m] using h
  have hM : HasDerivAt (fun a : ℝ => ρ * (a * m + 1/2 * a^4 * q)) (ρ*m) 0 := by
    have ht := hasDerivAt_id' (0 : ℝ)
    convert! ((ht.mul_const m).add
      (((ht.pow 4).const_mul (1/2)).mul_const q)).const_mul ρ using 1
    norm_num
  obtain ⟨δ, hδ, h⟩ := ((hF.sub_const (f x)).sub hM).exists_right_lt_of_neg
    (show m - ρ*m < 0 by dsimp [m]; nlinarith)
  exact ⟨δ, hδ, fun a ha ha' => sub_neg.mp (by simpa [hx, m, q] using! h ha ha')⟩

private lemma strict_second (hf : ContDiffAt ℝ 2 f x) (hρ : ρ < 1)
    (hx : gradient f x = 0) (hd : hessianQuadraticAt f x d < 0) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      f (x + t • d) - f x < ρ * (1/2 * t^2 * hessianQuadraticAt f x d) := by
  let q := hessianQuadraticAt f x d
  let P := fun t : ℝ => x + t • d
  let G := fun t => inner ℝ (gradient f (P t)) d - t * (ρ*q)
  let J := fun t => f (P t) - f x - ρ * (1/2 * t^2 * q)
  have hP (t : ℝ) : HasDerivAt P d t := by
    simpa [P] using ((hasDerivAt_id' t).smul_const d).const_add x
  have h0 : P 0 = x := by simp [P]
  have hg : HasDerivAt G (q - ρ*q) 0 := by
    have hc : ContDiffAt ℝ 1 (gradient f) (P 0) := by
      rw [h0]
      exact hf.gradient_succ (n := 1)
    have h := HasFDerivAt.comp_hasDerivAt 0 hc.differentiableAt_one.hasFDerivAt (hP 0)
    have h' := (h.inner ℝ (hasDerivAt_const (0 : ℝ) d)).sub
      ((hasDerivAt_id' (0 : ℝ)).mul_const (ρ*q))
    simpa only [Function.comp_def, h0, inner_zero_right, zero_add, one_mul, G, q,
      hessianQuadraticAt, hessianAt, real_inner_comm d] using! h'
  obtain ⟨δ, hδ, hneg⟩ := exists_posInterval_lt_zero_of_hasDerivAt_neg_zero hg
    (by dsimp [q]; nlinarith) (by simp only [G, h0, hx, inner_zero_left, zero_mul, sub_zero])
  have hj : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt J (G t) t := by
    have ht : Tendsto P (𝓝 0) (𝓝 x) := h0 ▸ (hP 0).continuousAt
    filter_upwards [ht.eventually (hf.eventually (by norm_num))] with t h
    have hF := HasFDerivAt.comp_hasDerivAt t
      (h.differentiableAt (by norm_num)).hasGradientAt.hasFDerivAt (hP t)
    have hM := ((((hasDerivAt_id' t).pow 2).const_mul (1/2)).mul_const q).const_mul ρ
    convert! (hF.sub_const (f x)).sub hM using 1
    simp [G]
    ring
  obtain ⟨r, hr, hJ⟩ := Metric.eventually_nhds_iff.mp hj
  refine ⟨min r δ, lt_min hr hδ, ?_⟩
  intro t ht htd
  have hdJ (a : ℝ) (ha : a ∈ Set.Icc 0 t) : HasDerivAt J (G a) a := by
    apply hJ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ha.1]
    exact ha.2.trans_lt (lt_min_iff.mp htd).1
  obtain ⟨a, ha, he⟩ := exists_deriv_eq_slope J ht
    (fun a h => (hdJ a h).continuousAt.continuousWithinAt)
    (fun a h => (hdJ a (Set.Ioo_subset_Icc_self h)).differentiableAt.differentiableWithinAt)
  rw [(hdJ a (Set.Ioo_subset_Icc_self ha)).deriv, sub_zero] at he
  have neg := hneg a ha.1 (ha.2.trans (lt_min_iff.mp htd).2)
  rw [he, div_neg_iff] at neg
  have hlt : J t < J 0 := sub_neg.mp ((neg.resolve_left (by rintro ⟨_, h⟩; linarith)).1)
  have hz : J 0 = 0 := by simp [J, h0]
  exact sub_neg.mp (hlt.trans_eq hz)

/-- Under strict first-order descent, or strict negative curvature at a
stationary point with zero first direction, some geometric trial lies in the
smooth region and satisfies the arc Armijo test with a strict margin. -/
theorem exists_strict_trial {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hρ : ρ < 1) (hf : ContDiffAt ℝ 2 f x)
    (h : inner ℝ s (gradient f x) < 0 ∨
      s = 0 ∧ gradient f x = 0 ∧ hessianQuadraticAt f x d < 0) :
    ∃ j : ℕ, ContDiffAt ℝ 2 f (x + γ^j • s + (γ^j)^2 • d) ∧
      f (x + γ^j • s + (γ^j)^2 • d) - f x <
        ρ * (γ^j * inner ℝ s (gradient f x) +
          (1/2) * γ^(4*j) * hessianQuadraticAt f x d) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2
  have hp : Tendsto (fun j : ℕ => x + γ^j • s + (γ^j)^2 • d) atTop (𝓝 x) := by
    simpa using! ((ht.smul_const s).const_add x).add ((ht.pow 2).smul_const d)
  apply Eventually.exists (f := (atTop : Filter ℕ))
  apply (hp.eventually (hf.eventually (by norm_num))).and
  rcases h with hs | ⟨rfl, hx, hd⟩
  · obtain ⟨δ, hδ, h⟩ := strict_first hf hρ hs d
    filter_upwards [ht.eventually (gt_mem_nhds hδ)] with j hj
    rw [Nat.mul_comm 4 j, pow_mul]
    exact h _ (pow_pos hγ.1 _) hj
  · obtain ⟨δ, hδ, h⟩ := strict_second hf hρ hx hd
    have ht' : Tendsto (fun j : ℕ => (γ^j)^2) atTop (𝓝 0) := by simpa using! ht.pow 2
    filter_upwards [ht'.eventually (gt_mem_nhds hδ)] with j hj
    rw [smul_zero, add_zero, inner_zero_left, mul_zero, zero_add, Nat.mul_comm 4 j,
      pow_mul, show (γ ^ j) ^ 4 = ((γ^j)^2)^2 by ring]
    exact h _ (pow_pos (pow_pos hγ.1 _) _) hj

end Goldfarb

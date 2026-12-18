/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.SQP.PowellYuan.Penalty
public import ReasLib.Optimization.EqualityConstrained.SQP.Bounds
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Powell–Yuan trial derivatives

Each attempted steplength belongs to the half-open unit interval. The
affine interpolation of the two multiplier values has a simple derivative
at the base point. The part of the slope independent of the current
penalty is controlled by a quadratic form and a bilinear error term.
-/

public section

namespace PowellYuanMethod

/-- Every live trial, including each failed trial, has a strictly
positive steplength bounded by one. -/
theorem beta_mem_Ioc {n me mi : ℕ} {p : PowellYuanMethod n me mi} {k i : ℕ}
    (hk : p.Live k) (hi : i ≤ p.acceptedInnerIndex k) :
    p.beta k i ∈ Set.Ioc (0 : ℝ) 1 := by
  have hl := hk.2 k hk.1 le_rfl
  induction i with
  | zero =>
    rw [p.beta_zero_at hk.1 hl]
    exact ⟨zero_lt_one,le_rfl⟩
  | succ i ih =>
    obtain ⟨h₁,h₂⟩ := p.backtrackingInterval_at hk.1 hl (show i < _ from hi)
    obtain ⟨h₃,h₄⟩ := ih (Nat.le_of_succ_le hi)
    exact ⟨lt_of_lt_of_le (mul_pos p.beta₁_mem.1 h₃) h₁,
      h₂.trans (mul_le_one₀ p.beta₂_mem.2.le h₃.le h₄)⟩

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Recover the penalty-independent derivative from any positive trial.
Only the endpoint multiplier values enter the derivative. -/
theorem affine_trial_slope {f : E → ℝ} {c : E → F} {x d g : E} {C : E →L[ℝ] F}
    {u w : F} {b σ s : ℝ} {φ : ℝ → ℝ}
    (hf : HasGradientAt f g x) (hc : HasFDerivAt c C x) (hd : C d = -c x)
    (hb : 0 < b) (hs : HasDerivAt φ s 0)
    (hφ : ∀ a, φ (a*b) = f (x + (a*b) • d) -
      inner ℝ (u + a • (w-u)) (c (x + (a*b) • d)) + 1/2 * σ * ‖c (x + (a*b) • d)‖^2) :
    s + σ * ‖c x‖^2 = inner ℝ g d + inner ℝ u (c x) - inner ℝ (w-u) (c x) / b := by
  let y := fun a : ℝ => x + (a*b) • d
  have hy : HasDerivAt y (b • d) 0 := by
    simpa only [one_mul] using
      ((((hasDerivAt_id' (0 : ℝ)).mul_const b).smul_const d).const_add x)
  have he : y 0 = x := by simp [y]
  have hc' := (show HasFDerivAt c C (y 0) from he.symm ▸ hc).comp_hasDerivAt 0 hy
  have hf' := (show HasGradientAt f g (y 0) from he.symm ▸ hf).hasFDerivAt.comp_hasDerivAt 0 hy
  have hw := ((hasDerivAt_id' (0 : ℝ)).smul_const (w-u)).const_add u
  have ht := (hf'.sub (hw.inner ℝ hc')).add (hc'.norm_sq.const_mul (1/2 * σ))
  have hl : HasDerivAt (fun a => φ (a*b)) (s*b) 0 := by
    have hh := (show HasDerivAt φ s (0*b) from by simpa using hs).comp 0
      ((hasDerivAt_id' (0 : ℝ)).mul_const b)
    simpa [Function.comp_def] using hh
  have h := hl.unique (ht.congr_of_eventuallyEq (Filter.Eventually.of_forall hφ))
  simp only [he,Function.comp_apply,zero_smul,add_zero,one_smul,map_smul,hd,
    InnerProductSpace.toDual_apply_apply,smul_eq_mul,real_inner_smul_right,
    inner_neg_right,real_inner_self_eq_norm_sq] at h
  apply (mul_right_cancel₀ hb.ne')
  rw [sub_mul,div_mul_cancel₀ _ hb.ne']
  linarith only [h]

/-- Control of the penalty-free slope under a Lipschitz estimate on the
change of multiplier. The bound is uniform in all positive steplengths. -/
theorem slope_le_of_multiplier_bound [FiniteDimensional ℝ F]
    {A : F →L[ℝ] E} {B : E →L[ℝ] E} {g d : E} {c u w : F} {b a M R L : ℝ}
    (h : isSqpSubproblemSolution g B A c d) (hinj : Function.Injective A)
    (hB : ‖B‖ ≤ M) (hR : ‖A.gramLeftInverse‖ ≤ R) (hu : u = A.gramLeftInverse g)
    (hb : 0 < b) (hw : ‖w-u‖ ≤ L * (b * ‖d‖))
    (ha : a = inner ℝ g d + inner ℝ u c - inner ℝ (w-u) c / b) :
    a ≤ -inner ℝ d (B d) + (M * R + L) * ‖d‖ * ‖c‖ := by
  have hg := h.linear_part_le hinj hB hR
  rw [← hu] at hg
  have ht : -inner ℝ (w-u) c / b ≤ L * ‖d‖ * ‖c‖ := by
    rw [div_le_iff₀ hb]
    have he := (neg_le_abs _).trans (abs_real_inner_le_norm (w-u) c)
    linarith only [he,mul_le_mul_of_nonneg_right hw (norm_nonneg c)]
  rw [neg_div] at ht
  linarith only [ha,ht,hg]

end PowellYuanMethod

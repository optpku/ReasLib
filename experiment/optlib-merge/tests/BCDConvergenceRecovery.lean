import ReasLib.Analysis.KurdykaLojasiewicz.Convergence
/-
Copyright (c) 2024 Chenyi Li, Bowen Yang, Yifan Bai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Bowen Yang, Yifan Bai

Optlib BCD convergence source recovery using canonical ReasLib interfaces.
-/
import ReasLib.Analysis.MetricSpace.Sequence
import «experiment».«optlib-merge».tests.FrechetSmoothRecovery
import «experiment».«optlib-merge».tests.BCDSchemeRecovery
import «experiment».«optlib-merge».tests.NonconvexProximalRecovery
import «experiment».«optlib-merge».tests.KLUniformRecovery
import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Basic
import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct
import ReasLib.Analysis.Series.SummationByParts
import ReasLib.Analysis.Calculus.LSmooth.UpperBound
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic
noncomputable section
open Set Bornology Filter BigOperators Topology InnerProductSpace
open OptlibRecovery.BCDScheme OptlibRecovery.BCDScheme.BCD
open OptlibRecovery.Frechet OptlibRecovery.ProxViews OptlibRecovery.KL
namespace OptlibRecovery.BCDConvergence
section cluster
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def limit_set (z : ℕ → E) := {x | MapClusterPt x atTop z}
end cluster
section block_subdifferential
variable {E : Type*} [NormedAddCommGroup E]
lemma infEdist_bound {s : Set E} : ∀ x ∈ s, ENNReal.ofReal ‖x‖ ≥ EMetric.infEdist 0 s := by
  intro x hx
  simpa only [edist_dist, dist_zero_left] using Metric.infEDist_le_edist_of_mem (x := (0:E)) hx
variable {F : Type*} [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {f : E → ℝ} {g : F → ℝ} {x u : E} {y v : F}
lemma f_subdiff_block (hf : u ∈ f_subdifferential f x) (hg : v ∈ f_subdifferential g y) :
    WithLp.toLp 2 (u,v) ∈ f_subdifferential
      (fun z : WithLp 2 (E × F) => f z.fst + g z.snd) (WithLp.toLp 2 (x,y)) := by
  rw [f_subdifferential_eq] at hf hg ⊢
  change toDualMap ℝ E u ∈ frechetSubdifferentialAt f x at hf
  change toDualMap ℝ F v ∈ frechetSubdifferentialAt g y at hg
  change toDualMap ℝ (WithLp 2 (E × F)) (WithLp.toLp 2 (u,v)) ∈
    frechetSubdifferentialAt (fun z : WithLp 2 (E × F) => f z.fst + g z.snd) (WithLp.toLp 2 (x,y))
  have hfst := (WithLp.fstL 2 ℝ E F).comp_mem_frechetSubdifferentialAt
    (x := WithLp.toLp 2 (x,y)) hf
  have hsnd := (WithLp.sndL 2 ℝ E F).comp_mem_frechetSubdifferentialAt
    (x := WithLp.toLp 2 (x,y)) hg
  convert add_mem_frechetSubdifferentialAt hfst hsnd using 1
end block_subdifferential

private lemma StrictMono_nat (φ : ℕ → ℕ) (hφ : StrictMono φ) : ∀ n, n ≤ (φ n) := fun n ↦ hφ.id_le n

private lemma final (m : ℕ) {α : ℕ → ℕ} (monoa : StrictMono α) : ∃ n : ℕ, m ≤ α n := by
  induction' m with m ih
  · use 1; linarith
  rcases ih with ⟨n, ieqq⟩
  use n + 1
  have : α n + 1 ≤ α (n + 1):= by
    apply Nat.succ_le_iff.mpr
    apply monoa; norm_num
  linarith


private lemma concave_deriv_bound {φ : ℝ → ℝ} {η x y : ℝ} (h : φ ∈ desingularizing_function η)
    (hx : x ∈ Ioo 0 η) (hy : y ∈ Ioo 0 η) : φ x - φ y ≥ deriv φ x * (x - y) := by
  obtain ⟨h1, _, _, _, h6⟩ := h
  have hdiff := differentiableAt_of_deriv_ne_zero (ne_of_gt (h6 _ hx))
  let hx' := Ioo_subset_Ico_self hx
  let hy' := Ioo_subset_Ico_self hy
  rcases eq_or_ne x y with heq | hne
  · rw [heq]; simp only [sub_self, mul_zero, ge_iff_le, le_refl]
  · rw [← lt_or_lt_iff_ne] at hne
    rcases hne with ygt | xgt
    · obtain h := ConcaveOn.slope_le_deriv h1 hx' hy' ygt hdiff
      rw [slope_def_field, div_le_iff₀] at h
      repeat linarith
    · obtain h := ConcaveOn.deriv_le_slope h1 hy' hx' xgt hdiff
      rw [slope_def_field, le_div_iff₀] at h
      repeat linarith

private lemma sq_le_mul_le_mean {a b c : ℝ} (h : a ^ 2 ≤ b * c) (hpos : 0 ≤ b + c) : 2 * a ≤ b + c := by
  have : 4 * b * c ≤ (b + c) ^ 2 := by
    have : 0 ≤ (b - c) ^ 2 := sq_nonneg _
    rw [add_sq]; linarith
  exact (abs_le_of_sq_le_sq' (by linarith) hpos).2

private lemma ENNReal.mul_pos_real {a : ℝ} {b : ENNReal} (ha : a > 0) (hm : 1 ≤ ENNReal.ofReal a * b)
    (hb : b < ⊤) : a * ENNReal.toReal b ≥ (1 : ℝ) := by
  lift a to NNReal using (by linarith)
  lift b to NNReal using LT.lt.ne_top hb
  simp at hm; simp; rw [← NNReal.coe_mul]
  rw [← ENNReal.coe_mul] at hm
  rwa [ENNReal.one_le_coe_iff] at hm


section Convergence
variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {f : E → ℝ} {g : F → ℝ} {H : WithLp 2 (E × F) → ℝ} {x0 : E} {y0 : F} {l : NNReal}
variable {alg : BCD f g H l x0 y0}
theorem PALM_Descent (h : E → ℝ) {h' : E → E} (Lₕ : NNReal)
    (h₁ : ∀ x₁ : E, HasGradientAt h (h' x₁) x₁) (h₂ : LipschitzWith Lₕ h')
    (σ : E → ℝ) (t : ℝ) (h₅ : 0 < t) :
    ∀ (u : E), ∀ u₁ ∈ prox_set (fun a ↦ t * (σ a)) (u - t • (h' u)),
    h u₁ + σ u₁ ≤ h u + σ u - 1 / 2 * (1 / t - Lₕ) * ‖u₁ - u‖ ^ 2 := by
  intro u u₁ hu₁
  have hsmooth : is_l_smooth_on h univ Lₕ := by
    apply is_l_smooth_on_iff_lipschitzOnWith_gradient.mpr
    refine ⟨fun x _ => (h₁ x).differentiableAt, ?_⟩
    rw [gradient_eq h₁]
    exact lipschitzOnWith_univ.mpr h₂
  have hm := hsmooth.upper_bound convex_univ (mem_univ u) (mem_univ u₁)
  rw [(h₁ u).hasFDerivAt.fderiv, toDual_apply_apply] at hm
  have hp : u₁ ∈ prox[(t • σ).toEReal] (u-t • h' u) :=
    (prox_prop_iff (t • σ) (u-t • h' u) u₁).mp hu₁
  convert proximal_descent_of_quadratic_upper_model h₅ hp hm using 1 <;> ring

theorem Sufficient_Descent1 (γ : ℝ) (hγ : γ > 1)
    (ck : ∀ k, alg.c k = 1 / (γ * l)) (dk : ∀ k, alg.d k = 1 / (γ * l)) :
    ∃ ρ₁ > 0, ρ₁ = (γ - 1) * l ∧ ∀ k, ρ₁ / 2 * ‖alg.z (k+1) - alg.z k‖ ^ 2
      ≤ alg.ψ (alg.z k) -alg.ψ (alg.z (k + 1)) := by
  use (γ - 1) * l
  let ρ₁ := (γ - 1) * l
  constructor; apply mul_pos; linarith; exact alg.lpos;
  constructor; rfl
  obtain ⟨l1, l2⟩ := alg.coordinate_lip
  intro k
  have hHf : H (WithLp.toLp 2 (alg.x (k + 1), alg.y k)) + f (alg.x (k + 1)) ≤ H (WithLp.toLp 2 (alg.x k, alg.y k)) + f (alg.x k)
      - 1 / 2 * (γ - 1) * l * ‖alg.x (k + 1) - alg.x k‖ ^ 2 := by
    let h  := fun x ↦ H (WithLp.toLp 2 (x,alg.y k))
    let h' := fun x ↦ grad_fst H (alg.y k) x
    have h1 : ∀ x₁ : E, HasGradientAt h (h' x₁) x₁ := by
      intro x
      apply DifferentiableAt.hasGradientAt
      apply diff_prod₁; apply ContDiff.differentiable alg.conf (by simp)
    obtain prop := PALM_Descent h l h1 (l1 _) f (alg.c k) (alg.cpos γ hγ ck k) (alg.x _) (alg.x _)
    apply le_of_eq_of_le' _ (prop (by rw [prox_set]; simp; exact (alg.s₁ k)))
    rw [ck, one_div_one_div]; ring

  have hHg : H (WithLp.toLp 2 (alg.x (k + 1), alg.y (k + 1))) + g (alg.y (k + 1)) ≤ H (WithLp.toLp 2 (alg.x (k + 1), alg.y k))
      + g (alg.y k) - 1 / 2 * (γ - 1) * l * ‖alg.y (k + 1) - alg.y k‖ ^ 2 := by
    let h := fun y ↦ H (WithLp.toLp 2 (alg.x (k + 1), y))
    let h':= fun y ↦ grad_snd H (alg.x (k + 1)) y
    have h1 : ∀ y₁ : F, HasGradientAt h (h' y₁) y₁ := by
      intro y
      apply DifferentiableAt.hasGradientAt
      apply diff_prod₂; apply ContDiff.differentiable alg.conf (by simp)
    obtain prop := PALM_Descent h l h1 (l2 _) g (alg.d k) (alg.dpos γ hγ dk k) (alg.y k) (alg.y _)
    apply le_of_eq_of_le' _ (prop (by rw [prox_set]; simp; exact (alg.s₂ k)))
    rw [dk, one_div_one_div]; ring

  have eq (k : ℕ) : alg.ψ (alg.z k) = H (WithLp.toLp 2 (alg.x k, alg.y k)) + f (alg.x k) + g (alg.y k) := by
    rw [BCD.ψ]; nth_rw 2 [add_assoc]; nth_rw 1 [add_comm]
    apply add_right_cancel_iff.2; rfl
  calc
    _ = H (WithLp.toLp 2 (alg.x k, alg.y k)) + f (alg.x k) + g (alg.y k) - H (WithLp.toLp 2 (alg.x (k + 1), alg.y (k + 1)))
        - f (alg.x (k + 1)) - g (alg.y (k + 1)) := by rw [eq k, eq (k + 1)]; ring
    _ ≥ 1 / 2 * (γ - 1) * l * (‖alg.x (k + 1) - alg.x k‖ ^ 2
        + ‖alg.y (k + 1) - alg.y k‖ ^ 2) := by linarith [hHf,hHg]
    _ = 1 / 2 * ρ₁ * (‖alg.x (k + 1) - alg.x k‖ ^ 2 + ‖alg.y (k + 1) - alg.y k‖ ^ 2) := by
      unfold ρ₁; nth_rw 2 [mul_assoc]
    _ = _ := by
      simp only [WithLp.prod_norm_sq_eq_of_L2]
      rw [WithLp.sub_fst, WithLp.sub_snd, BCD.z, BCD.z]
      dsimp [ρ₁]; ring_nf <;> simp

/- the value is monotone -/
theorem Sufficient_Descent2 (γ : ℝ) (hγ : γ > 1)
    (ck : ∀ k, alg.c k = 1 / (γ * l)) (dk : ∀ k, alg.d k = 1 / (γ * l)) :
    ∀ (k : ℕ), alg.ψ (alg.z (k + 1)) ≤ alg.ψ (alg.z k) := by
  rcases Sufficient_Descent1 γ hγ ck dk with ⟨ρ₁, ⟨hρ₁, ⟨_, h2⟩⟩⟩
  intro k; specialize h2 k
  have hne : 0 ≤ ρ₁ / 2 * ‖alg.z (k + 1) - alg.z k‖ ^ 2 := by positivity
  linarith

/- The difference series squares are summable-/
private lemma summable_step_squares (γ : ℝ) (hγ : γ > 1)
    (ck : ∀ k, alg.c k = 1 / (γ * l)) (dk : ∀ k, alg.d k = 1 / (γ * l))
    (lbdψ : BddBelow (alg.ψ '' univ)) :
    Summable (fun k => ‖alg.z (k+1)-alg.z k‖ ^ 2) := by
  obtain ⟨r, hr, _, hstep⟩ := Sufficient_Descent1 γ hγ ck dk
  obtain ⟨L,hL⟩ := lbdψ
  have hs := Real.summable_of_nonneg_of_le_sub
    (V := fun n => alg.ψ (alg.z n)) (L := L)
    (fun n => hL ⟨alg.z n, mem_univ _, rfl⟩)
    (fun n => mul_nonneg (div_nonneg hr.le (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _)) hstep
  exact (summable_mul_left_iff (ne_of_gt (div_pos hr zero_lt_two))).mp hs

theorem Sufficient_Descent3 (γ : ℝ) (hγ : γ > 1) (ck: ∀ k, alg.c k = 1 / (γ * l))
    (dk: ∀ k, alg.d k = 1 / (γ * l)) (lbdψ : BddBelow (alg.ψ '' univ)) :
    ∃ (A : ℝ), Tendsto (fun (n : ℕ) ↦ ∑ k ∈ Finset.range n,
      ‖alg.z (k + 1) - alg.z k‖ ^ 2) atTop (𝓝 A) := by
  have hs := summable_step_squares γ hγ ck dk lbdψ
  exact ⟨_, hs.hasSum.tendsto_sum_nat⟩

theorem Sufficient_Descent4 (γ : ℝ) (hγ : γ > 1) (ck: ∀ k, alg.c k = 1 / (γ * l))
    (dk: ∀ k, alg.d k = 1 / (γ * l)) (lbdψ : BddBelow (alg.ψ '' univ)):
    Tendsto (fun k ↦ ‖alg.z (k + 1) - alg.z k‖) atTop (𝓝 0) :=by
  have hs := (summable_step_squares γ hγ ck dk lbdψ).tendsto_atTop_zero
  simpa using hs.sqrt

private lemma l2_norm_le_coordinate_sum (w : WithLp 2 (E × F)) :
    ‖w‖ ≤ ‖w.fst‖ + ‖w.snd‖ := by
  have he : w = WithLp.toLp 2 (w.fst, (0:F)) + WithLp.toLp 2 ((0:E),w.snd) := by
    apply (WithLp.equiv 2 (E × F)).injective
    ext <;> simp [WithLp.equiv]
  calc
    ‖w‖ = ‖WithLp.toLp 2 (w.fst, (0:F)) + WithLp.toLp 2 ((0:E),w.snd)‖ := congrArg norm he
    _ ≤ ‖WithLp.toLp 2 (w.fst, (0:F))‖ + ‖WithLp.toLp 2 ((0:E),w.snd)‖ := norm_add_le _ _
    _ = _ := by simp

theorem Ψ_subdiff_bound (γ : ℝ) (hγ : γ > 1)
    (ck : ∀ k, alg.c k = 1 / (γ * l)) (dk : ∀ k, alg.d k = 1 / (γ * l)) :
    ∃ ρ > 0, ∀ k, ∃ dΨ ∈ f_subdifferential alg.ψ (alg.z (k+1)),
      ‖dΨ‖ ≤ ρ * ‖alg.z (k+1)-alg.z k‖ := by
  refine ⟨l * (2*γ+2), mul_pos alg.lpos (by linarith), fun k => ?_⟩
  refine ⟨alg.subdiff k, ?_, ?_⟩
  · apply f_subdiff_add_smooth
    · apply f_subdiff_block
      · have := f_subdiff_smul_prox (alg.s₁ k) (alg.cpos γ hγ ck k)
        rwa [sub_right_comm, smul_sub, inv_smul_smul₀ (ne_of_gt (alg.cpos γ hγ ck k))] at this
      · have := f_subdiff_smul_prox (alg.s₂ k) (alg.dpos γ hγ dk k)
        rwa [sub_right_comm, smul_sub, inv_smul_smul₀ (ne_of_gt (alg.dpos γ hγ dk k))] at this
    exact (alg.Hdiff _).hasGradientAt
  have hx : ‖alg.x (k+1)-alg.x k‖ ≤ ‖alg.z (k+1)-alg.z k‖ :=
    WithLp.norm_fst_le E (alg.z (k+1)-alg.z k)
  have hy : ‖alg.y (k+1)-alg.y k‖ ≤ ‖alg.z (k+1)-alg.z k‖ :=
    WithLp.norm_snd_le E (alg.z (k+1)-alg.z k)
  have hg₁ := (lip_grad_fst_of_lip alg.Hdiff alg.lip).norm_sub_le (alg.z (k+1)) (alg.z k)
  have hg₂ := (alg.coordinate_lip.2 (alg.x (k+1))).norm_sub_le (alg.y (k+1)) (alg.y k)
  have hcoef : 0 ≤ γ * (l:ℝ) := mul_nonneg (by linarith) alg.lpos.le
  have hc : ‖(alg.c k)⁻¹ • (alg.x k-alg.x (k+1))‖ ≤ γ*l*‖alg.z (k+1)-alg.z k‖ := by
    rw [norm_smul, Real.norm_eq_abs, ck, one_div, inv_inv, abs_of_nonneg hcoef, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left hx hcoef
  have hd : ‖(alg.d k)⁻¹ • (alg.y k-alg.y (k+1))‖ ≤ γ*l*‖alg.z (k+1)-alg.z k‖ := by
    rw [norm_smul, Real.norm_eq_abs, dk, one_div, inv_inv, abs_of_nonneg hcoef, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left hy hcoef
  have hfirst : ‖(alg.subdiff k).fst‖ ≤ l*(γ+1)*‖alg.z (k+1)-alg.z k‖ := by
    have he : (alg.subdiff k).fst = (alg.c k)⁻¹ • (alg.x k-alg.x (k+1)) +
        (grad_fst H (alg.y (k+1)) (alg.x (k+1)) - grad_fst H (alg.y k) (alg.x k)) := by
      change ((alg.c k)⁻¹ • (alg.x k-alg.x (k+1)) - grad_fst H (alg.y k) (alg.x k)) +
        (gradient H (WithLp.toLp 2 (alg.x (k+1),alg.y (k+1)))).fst = _
      rw [grad_fst_eq alg.Hdiff]
      abel
    rw [he]
    have htriangle := norm_add_le ((alg.c k)⁻¹ • (alg.x k-alg.x (k+1)))
      (grad_fst H (alg.y (k+1)) (alg.x (k+1)) - grad_fst H (alg.y k) (alg.x k))
    change ‖grad_fst H (alg.y (k+1)) (alg.x (k+1)) - grad_fst H (alg.y k) (alg.x k)‖ ≤ _ at hg₁
    nlinarith
  have hsecond : ‖(alg.subdiff k).snd‖ ≤ l*(γ+1)*‖alg.z (k+1)-alg.z k‖ := by
    have he : (alg.subdiff k).snd = (alg.d k)⁻¹ • (alg.y k-alg.y (k+1)) +
        (grad_snd H (alg.x (k+1)) (alg.y (k+1)) - grad_snd H (alg.x (k+1)) (alg.y k)) := by
      change ((alg.d k)⁻¹ • (alg.y k-alg.y (k+1)) - grad_snd H (alg.x (k+1)) (alg.y k)) +
        (gradient H (WithLp.toLp 2 (alg.x (k+1),alg.y (k+1)))).snd = _
      rw [grad_snd_eq alg.Hdiff]
      abel
    rw [he]
    have htriangle := norm_add_le ((alg.d k)⁻¹ • (alg.y k-alg.y (k+1)))
      (grad_snd H (alg.x (k+1)) (alg.y (k+1)) - grad_snd H (alg.x (k+1)) (alg.y k))
    have hh := mul_le_mul_of_nonneg_left hy alg.lpos.le
    nlinarith
  have hsum := l2_norm_le_coordinate_sum (alg.subdiff k)
  nlinarith
private lemma prev_subseq_tendsto (γ : ℝ) (hγ : γ > 1)
    (ck : ∀ k, alg.c k = 1 / (γ * l)) (dk : ∀ k, alg.d k = 1 / (γ * l))
    (lbdψ : BddBelow (alg.ψ '' univ)) (α : ℕ → ℕ) (zStar : WithLp 2 (E × F))
    (hα : StrictMono α) (hconv : Tendsto (fun n => alg.z (α n)) atTop (𝓝 zStar)) :
    Tendsto (fun n => alg.z (α n-1)) atTop (𝓝 zStar) := by
  have hidx : Tendsto (fun n => α n-1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hα.tendsto_atTop.eventually_ge_atTop (b+1)] with n hn
    omega
  have hd := (tendsto_zero_iff_norm_tendsto_zero.mpr
    (Sufficient_Descent4 γ hγ ck dk lbdψ)).comp hidx
  have hd' : Tendsto (fun n => alg.z (α n)-alg.z (α n-1)) atTop (𝓝 0) :=
    hd.congr' (by
      filter_upwards [hα.tendsto_atTop.eventually_ge_atTop 1] with n hn
      simp only [Function.comp_def, Nat.sub_add_cancel hn])
  have he : (fun n => alg.z (α n)-(alg.z (α n)-alg.z (α n-1))) =
      fun n => alg.z (α n-1) := by funext n; abel
  simpa only [he, sub_zero] using hconv.sub hd'

variable [properE : ProperSpace E] [properF : ProperSpace F]

include properE properF in
lemma fconv (γ : ℝ) (hγ : γ > 1) (ck : ∀ k, alg.c k = 1 / (γ * l)) (dk : ∀ k, alg.d k = 1 / (γ * l))
    (α : ℕ → ℕ) (z_ : WithLp 2 (E×F)) (monoa : StrictMono α)
    (conv : Tendsto (fun n ↦ alg.z (α n)) atTop (𝓝 z_))
    (bd : Bornology.IsBounded (alg.z '' univ)) (lbdψ : BddBelow (alg.ψ '' univ)) :
    Tendsto (fun n ↦ f (alg.z (α n)).fst) atTop (𝓝 (f z_.fst)) := by
  have hprev := prev_subseq_tendsto γ hγ ck dk lbdψ α z_ monoa conv
  have ht : 0 < 1 / (γ * (l:ℝ)) := div_pos zero_lt_one (mul_pos (by linarith) alg.lpos)
  have hx := ((WithLp.fstL 2 ℝ E F).continuous.tendsto z_).comp conv
  have hy := ((WithLp.sndL 2 ℝ E F).continuous.tendsto z_).comp conv
  have hxp := ((WithLp.fstL 2 ℝ E F).continuous.tendsto z_).comp hprev
  have hyp := ((WithLp.sndL 2 ℝ E F).continuous.tendsto z_).comp hprev
  have hg := ((lip_grad_fst_of_lip alg.Hdiff alg.lip).continuous.tendsto z_).comp hprev
  have ha := hxp.sub (hg.const_smul (1 / (γ * (l:ℝ))))
  apply tendsto_value_of_eventually_mem_prox ht (alg.hf z_.fst) hx ha
  filter_upwards [monoa.tendsto_atTop.eventually_ge_atTop 1] with n hn
  have hp := (prox_prop_iff (alg.c (α n-1) • f) _ _).mp (alg.s₁ (α n-1))
  simpa only [ck, Nat.sub_add_cancel hn, BCD.z, WithLp.fst, WithLp.snd,
    WithLp.ofLp_toLp] using hp

include properE properF in
lemma gconv (γ : ℝ) (hγ : γ > 1) (ck: ∀ k, alg.c k = 1 / (γ * l)) (dk: ∀ k, alg.d k = 1 / (γ * l))
    (α:ℕ→ℕ)(z_:WithLp 2 (E×F))(monoa:StrictMono α )(conv:Tendsto (fun n ↦ alg.z (α n)) atTop (𝓝 z_))
    (bd : Bornology.IsBounded (alg.z '' univ)) (lbdψ : BddBelow (alg.ψ '' univ)):
    Tendsto (fun n ↦ g (alg.z (α n)).snd) atTop (𝓝 (g z_.snd)):= by
  have hprev := prev_subseq_tendsto γ hγ ck dk lbdψ α z_ monoa conv
  have ht : 0 < 1 / (γ * (l:ℝ)) := div_pos zero_lt_one (mul_pos (by linarith) alg.lpos)
  have hx := ((WithLp.fstL 2 ℝ E F).continuous.tendsto z_).comp conv
  have hy := ((WithLp.sndL 2 ℝ E F).continuous.tendsto z_).comp conv
  have hxp := ((WithLp.fstL 2 ℝ E F).continuous.tendsto z_).comp hprev
  have hyp := ((WithLp.sndL 2 ℝ E F).continuous.tendsto z_).comp hprev
  have hhybrid : Tendsto (fun n => WithLp.toLp 2 (alg.x (α n), alg.y (α n-1)))
      atTop (𝓝 z_) := by
    exact ((WithLp.prod_continuous_toLp 2 E F).tendsto (z_.fst,z_.snd)).comp (hx.prodMk_nhds hyp)
  have hg := ((lip_grad_snd_of_lip alg.Hdiff alg.lip).continuous.tendsto z_).comp hhybrid
  have ha := hyp.sub (hg.const_smul (1 / (γ * (l:ℝ))))
  apply tendsto_value_of_eventually_mem_prox ht (alg.hg z_.snd) hy ha
  filter_upwards [monoa.tendsto_atTop.eventually_ge_atTop 1] with n hn
  have hp := (prox_prop_iff (alg.d (α n-1) • g) _ _).mp (alg.s₂ (α n-1))
  simpa only [dk, Nat.sub_add_cancel hn, BCD.z, WithLp.fst, WithLp.snd,
    WithLp.ofLp_toLp] using hp
attribute [local instance] Proper_Prod

private lemma compact_limit_set (bd : Bornology.IsBounded (alg.z '' univ)) :
    IsCompact (limit_set alg.z) := by
  apply bd.isCompact_closure.of_isClosed_subset isClosed_setOf_clusterPt
  intro x hx
  exact isClosed_closure.mem_of_mapClusterPt hx
    (Eventually.of_forall (fun n => subset_closure (mem_image_of_mem alg.z (mem_univ n))))

private lemma nonempty_limit_set (bd : Bornology.IsBounded (alg.z '' univ)) :
    (limit_set alg.z).Nonempty := by
  obtain ⟨x,_,hx⟩ := bd.isCompact_closure.exists_mapClusterPt_of_frequently (l := atTop) (f := alg.z)
    (Frequently.of_forall (fun n => subset_closure (mem_image_of_mem alg.z (mem_univ n))))
  exact ⟨x,hx⟩

include properE properF in
theorem psiconv (γ : ℝ) (hγ : γ > 1) (ck: ∀ k, alg.c k = 1 / (γ * l)) (dk: ∀ k, alg.d k = 1 / (γ * l))
    (α:ℕ→ℕ)(z_:WithLp 2 (E×F))(monoa:StrictMono α )(conv:Tendsto (fun n ↦ alg.z (α n)) atTop (𝓝 z_))
    (bd : Bornology.IsBounded (alg.z '' univ)) (lbdψ : BddBelow (alg.ψ '' univ)):
  Tendsto (fun n ↦ alg.ψ (alg.z (α n))) atTop (𝓝 (alg.ψ z_)):= by
  exact ((fconv γ hγ ck dk α z_ monoa conv bd lbdψ).add
    (gconv γ hγ ck dk α z_ monoa conv bd lbdψ)).add
    ((alg.conf.continuous.tendsto z_).comp conv)

include properE properF in
lemma limitset_property_1 (γ : ℝ) (hγ : γ > 1)
    (ck: ∀ k, alg.c k = 1 / (γ * l)) (dk: ∀ k, alg.d k = 1 / (γ * l))
    (bd : Bornology.IsBounded (alg.z '' univ)) (lbdψ : BddBelow (alg.ψ '' univ)):
    (limit_set alg.z).Nonempty ∧ ((limit_set alg.z) ⊆ critial_point alg.ψ) := by
  refine ⟨nonempty_limit_set bd, ?_⟩
  intro zStar hz
  obtain ⟨φ,hφ,hconv⟩ := MapClusterPt.tendsto_subseq hz
  obtain ⟨r,hr,hbound⟩ := Ψ_subdiff_bound γ hγ ck dk
  let v := fun n => Classical.choose (hbound (φ (n+1)-1))
  have hpos (n : ℕ) : 1 ≤ φ (n+1) := by have hh : n+1 ≤ φ (n+1) := hφ.id_le (n+1); omega
  have hm (n : ℕ) : v n ∈ f_subdifferential alg.ψ (alg.z (φ (n+1))) ∧
      ‖v n‖ ≤ r * ‖alg.z (φ (n+1))-alg.z (φ (n+1)-1)‖ := by
    have hh := Classical.choose_spec (hbound (φ (n+1)-1))
    simpa only [v, Nat.sub_add_cancel (hpos n)] using hh
  have hidx : Tendsto (fun n => φ (n+1)-1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    have hh : n+1 ≤ φ (n+1) := hφ.id_le (n+1)
    omega
  have hd := (Sufficient_Descent4 γ hγ ck dk lbdψ).comp hidx
  have he : (fun n => ‖alg.z (φ (n+1)-1+1)-alg.z (φ (n+1)-1)‖) =
      fun n => ‖alg.z (φ (n+1))-alg.z (φ (n+1)-1)‖ := by
    funext n; rw [Nat.sub_add_cancel (hpos n)]
  change Tendsto (fun n => ‖alg.z (φ (n+1)-1+1)-alg.z (φ (n+1)-1)‖) atTop (𝓝 0) at hd
  rw [he] at hd
  have hlim : Tendsto (fun n => r * ‖alg.z (φ (n+1))-alg.z (φ (n+1)-1)‖) atTop (𝓝 0) :=
    by simpa only [mul_zero] using hd.const_mul r
  have hv : Tendsto v atTop (𝓝 0) := squeeze_zero_norm (fun n => (hm n).2) hlim
  change (0 : WithLp 2 (E × F)) ∈ subdifferential alg.ψ zStar
  refine ⟨fun n => alg.z (φ (n+1)), ?_, ?_, v, fun n => ⟨(hm n).1,hv⟩⟩
  · exact (tendsto_add_atTop_iff_nat 1).mpr hconv
  · exact (tendsto_add_atTop_iff_nat 1).mpr (psiconv γ hγ ck dk φ zStar hφ hconv bd lbdψ)

include properE properF in
lemma limitset_property_2 (bd : Bornology.IsBounded (alg.z '' univ)) :
    Tendsto (fun n ↦ (EMetric.infEdist (alg.z n) (limit_set alg.z)).toReal) atTop (𝓝 0) := by
  have hmem : ∀ᶠ n in atTop, alg.z n ∈ closure (alg.z '' univ) :=
    Eventually.of_forall (fun n => subset_closure (mem_image_of_mem alg.z (mem_univ n)))
  have ht : Tendsto alg.z atTop (𝓝ˢ (limit_set alg.z)) :=
    bd.isCompact_closure.tendsto_nhdsSet_of_mapClusterPt hmem (fun x _ hx => hx)
  exact ((Metric.continuous_infDist_pt (limit_set alg.z)).tendsto_nhdsSet_nhds
    (fun x hx => Metric.infDist_zero_of_mem hx)).comp ht

include properE properF in
lemma limitset_property_3 (γ : ℝ) (hγ : γ > 1)
    (ck : ∀ k, alg.c k = 1 / (γ * l)) (dk : ∀ k, alg.d k = 1 / (γ * l))
    (bd : Bornology.IsBounded (alg.z '' univ))(lbdψ : BddBelow (alg.ψ '' univ)):
    IsCompact (limit_set alg.z) ∧ IsConnected (limit_set alg.z) := by
  refine ⟨compact_limit_set bd, ?_⟩
  have hb : Bornology.IsBounded (range alg.z) := by simpa only [image_univ] using bd
  apply hb.isConnected_setOf_mapClusterPt
  simpa only [dist_eq_norm] using Sufficient_Descent4 γ hγ ck dk lbdψ

include properE properF in
lemma limitset_property_4 (γ : ℝ) (hγ : γ > 1)
    (ck: ∀ k, alg.c k = 1 / (γ * l)) (dk: ∀ k, alg.d k = 1 / (γ * l))
    (bd : Bornology.IsBounded (alg.z '' univ)) (lbdψ : BddBelow (alg.ψ '' univ)):
    ∃ (c:ℝ) , ∀ x ∈ (limit_set alg.z) , alg.ψ x = c := by
  have hmono : Antitone (alg.ψ ∘ alg.z) := antitone_nat_of_succ_le (Sufficient_Descent2 γ hγ ck dk)
  have hlower : BddBelow (range (alg.ψ ∘ alg.z)) := by
    apply lbdψ.mono
    rintro _ ⟨n,rfl⟩
    exact ⟨alg.z n, mem_univ _, rfl⟩
  have ht := tendsto_atTop_ciInf hmono hlower
  refine ⟨⨅ n : ℕ, alg.ψ (alg.z n), fun x hx => ?_⟩
  obtain ⟨φ,hφ,hconv⟩ := MapClusterPt.tendsto_subseq hx
  exact tendsto_nhds_unique (psiconv γ hγ ck dk φ x hφ hconv bd lbdψ) (ht.comp hφ.tendsto_atTop)
include properE properF in
theorem Limited_length (γ : ℝ) (hγ : γ > 1)
    (ck : ∀ k, alg.c k = 1 / (γ * l)) (dk : ∀ k, alg.d k = 1 / (γ * l))
    (bd : Bornology.IsBounded (alg.z '' univ)) (hψ : KL_function alg.ψ)
    (lbdψ : BddBelow (alg.ψ '' univ)): ∃ M : ℝ, ∀ n,
    ∑ k ∈ Finset.range n, ‖alg.z (k + 1) - alg.z k‖ ≤ M := by
  have :∃ z_∈ closure (alg.z '' univ), ∃ α:ℕ → ℕ,StrictMono α∧Tendsto
      (fun n ↦ alg.z (α n)) atTop (𝓝 z_):= by
    have hcs : IsSeqCompact (closure (alg.z '' univ)) := by
      apply IsCompact.isSeqCompact
      exact bd.isCompact_closure
    have even n : alg.z n ∈ closure (alg.z '' univ) := subset_closure (mem_image_of_mem alg.z trivial)
    exact hcs.subseq_of_frequently_in (Filter.Frequently.of_forall even)
  rcases this with ⟨z_, _, α, ⟨monoa, conv⟩⟩
  rcases Sufficient_Descent1 γ hγ ck dk with ⟨ρ1,ρ1pos,suff_des⟩
  have z_in : z_ ∈ limit_set alg.z:= by
    simp [limit_set, MapClusterPt]
    apply ClusterPt.mono (ClusterPt.of_le_nhds conv)
    calc
      _ = map (fun n ↦ alg.z n) (map α atTop) := by
        rw [map_map]; rfl
      _ ≤ map (fun  n↦ alg.z n) atTop := map_mono (StrictMono.tendsto_atTop monoa)
  have final m : ∃ n : ℕ, m ≤ α n := by
    induction' m with m ih
    · use 1; linarith
    rcases ih with ⟨n, ieqq⟩
    use n + 1
    have : α n + 1 ≤ α (n + 1) := by
      apply Nat.succ_le_iff.mpr; apply monoa; norm_num
    linarith
  obtain psiconv := psiconv γ hγ ck dk α z_ monoa conv bd lbdψ
  have monopsi (m n : ℕ) : alg.ψ (alg.z (m + n)) ≤ alg.ψ (alg.z m):= by
    induction' n with n ih
    · simp
    exact Preorder.le_trans _ _ _ (Sufficient_Descent2 γ hγ ck dk (m + n)) ih
  by_cases h : ∀ n, alg.ψ (alg.z (α n)) > alg.ψ z_
  · have L1 : ∀ η > 0, ∃ l1 : ℕ, ∀ k ≥ l1, alg.ψ z_ < alg.ψ (alg.z k)
        ∧ alg.ψ (alg.z k) <alg.ψ z_ + η := by
      rintro η epos
      rcases (atTop_basis.tendsto_iff (nhds_basis_Ioo_pos (alg.ψ z_))).mp
        psiconv η epos with ⟨l1,_,ieq⟩
      use α l1; rintro k kge
      constructor
      rcases final k with ⟨m,kleam⟩
      calc
        _ < alg.ψ (alg.z (α m)) := h m
        _ = alg.ψ (alg.z (k + (α m - k))) := by
          congr; exact Eq.symm (Nat.add_sub_of_le kleam)
        _ ≤ alg.ψ (alg.z k) := monopsi k (α m - k)
      calc
        _ = alg.ψ (alg.z (α l1 + (k - α l1))):= by
          congr; exact Eq.symm (Nat.add_sub_of_le kge)
        _ ≤ alg.ψ (alg.z (α l1)) := by apply monopsi
        _ < alg.ψ z_ + η := (ieq l1 left_mem_Ici).2
    have L2 : ∀ ε > 0, ∃ l2, ∀k > l2, (EMetric.infEdist (alg.z k) (limit_set alg.z)).toReal< ε := by
      rintro ε epos
      rcases limitset_property_2 bd with tendt
      rcases (atTop_basis.tendsto_iff (nhds_basis_abs_sub_lt (0:ℝ))).mp tendt ε epos with ⟨l2,_,ieq⟩
      simp at ieq; exact ⟨l2, fun k kgt ↦ (ieq k (le_of_lt kgt))⟩
    -- have active (n:ℕ) (ngt0 : n>0) : alg.z n ∈ active_domain alg.ψ := by
    --   simp [active_domain]
    --   push_neg
    --   rcases Ψ_subdiff_bound γ hγ ck dk with ⟨_,_,ex⟩
    --   rcases ex (n-1) with ⟨ d,din,_⟩
    --   have : d ∈ subdifferential alg.ψ (alg.z n) := by
    --     apply subdifferential_subset
    --     rw [Nat.sub_add_cancel ngt0] at din; exact din
    --   apply Set.nonempty_of_mem this
    have wklpt : ∀ z0 ∈ (limit_set alg.z), KL_point alg.ψ z0 := by
      rintro z0 z0in; apply hψ
      simp [active_domain]
      intro empt
      have : (0 : WithLp 2 (E × F)) ∈ subdifferential alg.ψ z0 :=
        (limitset_property_1 γ hγ ck dk bd lbdψ).2 z0in
      rw [empt] at this; exact this
    have cons : is_constant_on alg.ψ (limit_set alg.z):= by
      simp [is_constant_on]
      intro x xin y yin
      rcases limitset_property_4 γ hγ  ck dk bd lbdψ with ⟨C,heq⟩
      rw [heq x xin,heq y yin]
    have kl: ∃ ε ∈ Set.Ioi (0 : ℝ), ∃ η ∈  Set.Ioi (0 : ℝ), ∃ φ ∈ desingularizing_function η, ∃ LL, ∀ n > LL,
        (alg.ψ z_ < alg.ψ (alg.z n) ∧ alg.ψ (alg.z n) < alg.ψ z_ + η) ∧ ENNReal.ofReal (deriv φ (alg.ψ (alg.z n)
        - alg.ψ z_)) * EMetric.infEdist 0 (subdifferential alg.ψ (alg.z n)) ≥ 1 := by
      rcases uniformized_KL_property (limitset_property_3 γ hγ ck dk bd lbdψ).1 wklpt cons
        with ⟨ε, eppos, η, etpos, φ, hφ, pro⟩
      rcases L1 η etpos with ⟨l1,lem1⟩
      rcases L2 ε eppos with ⟨l2,lem2⟩
      refine' ⟨ε,eppos,η,etpos,φ,hφ,max l1 l2,_⟩
      intro n ngt
      constructor
      · apply lem1 n (le_of_lt (lt_of_le_of_lt (le_max_left l1 l2) ngt))
      apply pro z_ z_in
      simp; constructor
      apply lem2
      apply lt_of_le_of_lt (le_max_right l1 l2) ngt
      constructor
      · exact (lem1 n (le_of_lt (lt_of_le_of_lt (le_max_left l1 l2) ngt))).1
      exact (lem1 n (le_of_lt (lt_of_le_of_lt (le_max_left l1 l2) ngt))).2
    rcases kl with ⟨ε, _, η, _, φ, hφ, LL, ieq⟩
    -- The rest of proof after using KL property
    let u := fun n => alg.ψ (alg.z (n+LL+1))
    let c := fun n => ‖alg.z (n+LL+1)-alg.z (n+LL)‖
    let slope := fun n => EMetric.infEdist 0
      (OptlibRecovery.Frechet.subdifferential alg.ψ (alg.z (n+LL+1)))
    obtain ⟨ρ,ρpos,hsgub⟩ := Ψ_subdiff_bound γ hγ ck dk
    have hφ' : IsKLDesingularizer φ η := by
      simpa only [desingularizing_function_eq, mem_setOf_eq] using hφ
    have hband n : u n-alg.ψ z_ ∈ Ioo 0 η := by
      have h := (ieq (n+LL+1) (by omega)).1
      constructor <;> dsimp [u] <;> linarith
    have hslope n : slope n ≤ ENNReal.ofReal (ρ*c n) := by
      obtain ⟨dpsi,hdp,hub⟩ := hsgub (n+LL)
      exact (infEdist_bound _ (subdifferential_subset _ _ hdp)).trans
        (ENNReal.ofReal_le_ofReal hub)
    have hdescent n : ρ1/2*c (n+1)^2 ≤ u n-u (n+1) := by
      have h := suff_des.2 (n+LL+1)
      simpa only [u,c,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
    have hsumc : Summable c := hφ'.summable_of_descent_of_slope_bound
      (by linarith : 0 < ρ1/2) ρpos.le (fun n => norm_nonneg _)
      hband hdescent hslope (fun n => (ieq (n+LL+1) (by omega)).2)
    have hsum : Summable (fun n => ‖alg.z (n+1)-alg.z n‖) :=
      (summable_nat_add_iff LL).mp hsumc
    refine ⟨∑' n, ‖alg.z (n+1)-alg.z n‖, fun n => ?_⟩
    exact hsum.sum_le_tsum (Finset.range n) (fun k _ => norm_nonneg _)
  push_neg at h; rcases h with ⟨n,eq⟩
  let N := α n
  have eq0 : ∀ i ≥ N, alg.z (i + 1) = alg.z i := by
    intro i ige
    have : ∀ k ≥ N, alg.ψ (alg.z k) = alg.ψ z_:= by
      intro k kge; apply le_antisymm
      calc
        _ = alg.ψ (alg.z (N + (k - N))) :=by
          congr; exact Eq.symm (Nat.add_sub_of_le kge)
        _ ≤ alg.ψ (alg.z N) := by apply monopsi
        _ ≤ alg.ψ (z_) := eq
      by_contra con; push_neg at con
      rcases final k with ⟨w,kleaw⟩
      have : alg.ψ z_≤ alg.ψ (alg.z k) := by
        apply le_of_tendsto psiconv
        apply atTop_basis.eventually_iff.mpr
        refine' ⟨w, trivial, _⟩
        intro x wlex
        have : α w ≤ α x := by
          by_cases ass : w = x
          · rw [ass]
          exact Nat.le_of_succ_le (monoa (Nat.lt_of_le_of_ne wlex ass))
        calc
          _ = alg.ψ (alg.z (k + (α x - k))) := by
            congr; exact Eq.symm (Nat.add_sub_of_le (by linarith))
          _ ≤ alg.ψ (alg.z k) := by apply monopsi
      linarith
    have : ‖alg.z (i + 1) - alg.z i‖ = 0:= by
      apply sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right _
        (half_pos ρ1pos)) (sq_nonneg _))
      calc
        _ ≤ alg.ψ (alg.z i) -alg.ψ (alg.z (i + 1)) := suff_des.2 i
        _ = 0 := by simp [this i ige,this (i+1) (Nat.le_add_right_of_le ige)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  use ∑ k ∈ Finset.range N, ‖alg.z (k + 1) - alg.z k‖
  intro n; by_cases nlen : n ≤ N
  · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono nlen) ?_
    exact fun a _ _ ↦norm_nonneg (alg.z (a + 1) - alg.z a)
  push_neg at nlen
  have eq0 : ∑ i ∈ (Finset.range n \ Finset.range N), ‖alg.z (i + 1) - alg.z i‖ = 0 := by
    apply Finset.sum_eq_zero; rintro x xin; simp at xin
    exact norm_sub_eq_zero_iff.mpr (eq0 x xin.2)
  refine Finset.sum_sdiff_le_sum_sdiff.mp ?_
  rw [eq0, Finset.sdiff_eq_empty_iff_subset.mpr
    (Finset.range_mono (Nat.le_of_succ_le nlen))]
  exact Preorder.le_refl 0

include properE properF in
theorem Convergence_to_critpt (γ : ℝ) (hγ : γ > 1)
    (ck : ∀ k, alg.c k = 1 / (γ * l)) (dk : ∀ k, alg.d k = 1 / (γ * l))
    (bd : Bornology.IsBounded (alg.z '' univ)) (hψ : KL_function alg.ψ)
    (lbdψ : BddBelow (alg.ψ '' univ)) : ∃ z_ : (WithLp 2 (E × F)),
    z_ ∈ (critial_point alg.ψ) ∧ Tendsto alg.z atTop (𝓝 z_):= by
  obtain ⟨M,hM⟩ := Limited_length γ hγ ck dk bd hψ lbdψ
  have hs : Summable (fun n => dist (alg.z n) (alg.z (n+1))) := by
    apply summable_of_sum_range_le (fun n => dist_nonneg) (c := M)
    intro n
    simpa only [dist_eq_norm'] using hM n
  obtain ⟨zStar,hconv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hs)
  refine ⟨zStar, ?_, hconv⟩
  exact (limitset_property_1 γ hγ ck dk bd lbdψ).2 (ClusterPt.of_le_nhds hconv)

end Convergence
end OptlibRecovery.BCDConvergence

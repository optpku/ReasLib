/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Tactic
public import Mathlib.Topology.Order.MonotoneConvergence
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Basic
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.InnerProduct.ClosedGraph
public import ReasLib.Analysis.KurdykaLojasiewicz.Convergence
public import ReasLib.Analysis.KurdykaLojasiewicz.Uniform
public import Lean.Elab.Tactic.Omega
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.UrysohnsLemma
public import ReasLib.Analysis.MetricSpace.Sequence
public import ReasLib.Lean.PrivateAccess
public import ReasLib.Optimization.Algorithms.BlockCoordinateDescent.Scheme

/-!
# Convergence of proximal block-coordinate descent

For a two-block orbit with a differentiable coupling and Lipschitz gradient,
bounds on the block steps give sufficient decrease of the objective and
control a Fréchet subgradient by the step length. Lower semicontinuity of
the block costs at cluster points gives convergence of the objective
along convergent subsequences and limiting criticality.

With compact orbit closure, a lower bound on the objective values and
Kurdyka–Łojasiewicz control at cluster points, the orbit has finite length
and converges to a critical point. Local square-root Kurdyka–Łojasiewicz
control gives geometric bounds on the objective gap and distance to the
limit along the tail of a convergent orbit.
-/

@[expose] public section

section
noncomputable section
open Set Bornology Filter BigOperators Topology InnerProductSpace

namespace BCD
private theorem scaled_prox_subgradient {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {f : X → ℝ} {x u : X} {c : ℝ}
    (h : x ∈ prox[(c • f).toEReal] u) (hc : 0 < c) :
    c⁻¹ • (u-x) ∈ innerProductFrechetSubdifferentialAt f x := by
  have hh := sub_mem_innerProductFrechetSubdifferentialAt_of_mem_prox h
  change toDualMap ℝ X (c⁻¹ • (u-x)) ∈ frechetSubdifferentialAt f x
  have hs := smul_mem_frechetSubdifferentialAt hh (inv_nonneg.mpr hc.le)
  simpa only [smul_smul,inv_mul_cancel₀ hc.ne',one_smul,map_smul,star_trivial] using hs

private theorem block_subgradient {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → ℝ} {g : F → ℝ} {x u : E} {y v : F}
    (hf : u ∈ innerProductFrechetSubdifferentialAt f x)
    (hg : v ∈ innerProductFrechetSubdifferentialAt g y) :
    WithLp.toLp 2 (u,v) ∈ innerProductFrechetSubdifferentialAt
      (fun z : WithLp 2 (E × F) => f z.fst+g z.snd) (WithLp.toLp 2 (x,y)) := by
  change toDualMap ℝ E u ∈ frechetSubdifferentialAt f x at hf
  change toDualMap ℝ F v ∈ frechetSubdifferentialAt g y at hg
  change toDualMap ℝ (WithLp 2 (E × F)) (WithLp.toLp 2 (u,v)) ∈
    frechetSubdifferentialAt (fun z : WithLp 2 (E × F) => f z.fst+g z.snd) _
  have hfst := (WithLp.fstL 2 ℝ E F).comp_mem_frechetSubdifferentialAt
    (x := WithLp.toLp 2 (x,y)) hf
  have hsnd := (WithLp.sndL 2 ℝ E F).comp_mem_frechetSubdifferentialAt
    (x := WithLp.toLp 2 (x,y)) hg
  convert! add_mem_frechetSubdifferentialAt hfst hsnd using 1

private theorem add_smooth_subgradient {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f g : X → ℝ} {x u v : X}
    (hu : u ∈ innerProductFrechetSubdifferentialAt f x) (hg : HasGradientAt g v x) :
    u+v ∈ innerProductFrechetSubdifferentialAt (f+g) x := by
  change toDualMap ℝ X (u+v) ∈ frechetSubdifferentialAt (f+g) x
  apply hg.hasFDerivAt.mem_frechetSubdifferentialAt_add_iff.mpr
  simpa only [map_add,toDual_apply_eq_toDualMap_apply,add_sub_cancel_right] using! hu

private lemma l2_norm_le_coordinate_sum {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : WithLp 2 (E × F)) :
    ‖w‖ ≤ ‖w.fst‖+‖w.snd‖ := by
  have he : w = WithLp.toLp 2 (w.fst,(0:F))+WithLp.toLp 2 ((0:E),w.snd) := by
    apply (WithLp.equiv 2 (E × F)).injective
    ext <;> simp [WithLp.equiv]
  calc
    ‖w‖ = ‖WithLp.toLp 2 (w.fst,(0:F))+WithLp.toLp 2 ((0:E),w.snd)‖ := congrArg norm he
    _ ≤ _ := norm_add_le _ _
    _ = _ := by simp

section
variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {f : E → ℝ} {g : F → ℝ} {H : WithLp 2 (E × F) → ℝ}
variable {L : NNReal} {t : ℝ} {z : ℕ → WithLp 2 (E × F)}

/- A Fréchet subgradient at the new iterate is controlled by the preceding step.
A common positive lower bound controls inverse steps; no upper bound or step convergence is needed. -/
theorem IsOrbit.exists_frechet_subgradient_bound_of_block_steps {c d : ℕ → ℝ} {m : ℝ}
    (horbit : IsOrbit f g H c d z)
    (hH : Differentiable ℝ H) (hLip : LipschitzWith L (gradient H)) (hm : 0 < m) (hc : ∀ k, m ≤ c k) (hd : ∀ k, m ≤ d k) :
    ∃ b : ℝ, 0 < b ∧ ∀ k, ∃ v ∈ innerProductFrechetSubdifferentialAt
      (objective f g H) (z (k+1)), ‖v‖ ≤ b * ‖z (k+1)-z k‖ := by
  let G₁ := fun (w : WithLp 2 (E × F)) => gradient (fun x => H (WithLp.toLp 2 (x,w.snd))) w.fst
  let G₂ := fun (w : WithLp 2 (E × F)) => gradient (fun y => H (WithLp.toLp 2 (w.fst,y))) w.snd
  have hfirst := WithLp.lipschitzWith_gradient_fst_slice hH hLip
  have hsecond := WithLp.lipschitzWith_gradient_snd_slice hH hLip
  have hcoef : 0 < m⁻¹+(L:ℝ) := add_pos_of_pos_of_nonneg (inv_pos.mpr hm) L.coe_nonneg
  refine ⟨2*(m⁻¹+(L:ℝ)),mul_pos zero_lt_two hcoef,fun k => ?_⟩
  have hck : 0 < c k := lt_of_lt_of_le hm (hc k)
  have hdk : 0 < d k := lt_of_lt_of_le hm (hd k)
  have hic : (c k)⁻¹ ≤ m⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hm (hc k)
  have hid : (d k)⁻¹ ≤ m⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hm (hd k)
  let w := WithLp.toLp 2 ((z (k+1)).fst,(z k).snd)
  let a₁ := (c k)⁻¹ • ((z k).fst-(z (k+1)).fst)-G₁ (z k)
  let a₂ := (d k)⁻¹ • ((z k).snd-(z (k+1)).snd)-G₂ w
  let v := WithLp.toLp 2 (a₁,a₂)+gradient H (z (k+1))
  refine ⟨v,?_,?_⟩
  · have hm₁ := scaled_prox_subgradient (horbit.1 k) hck
    have hm₂ := scaled_prox_subgradient (horbit.2 k) hdk
    rw [sub_right_comm,smul_sub,inv_smul_smul₀ hck.ne'] at hm₁
    rw [sub_right_comm,smul_sub,inv_smul_smul₀ hdk.ne'] at hm₂
    have hm₁' : a₁ ∈ innerProductFrechetSubdifferentialAt f (z (k+1)).fst := by
      simpa only [a₁,G₁] using hm₁
    have hm₂' : a₂ ∈ innerProductFrechetSubdifferentialAt g (z (k+1)).snd := by
      simpa only [a₂,G₂,w,WithLp.fst,WithLp.snd,WithLp.ofLp_toLp] using hm₂
    have he : WithLp.toLp 2 ((z (k+1)).fst,(z (k+1)).snd) = z (k+1) := by
      apply (WithLp.equiv 2 (E × F)).injective
      exact Prod.eta (WithLp.ofLp (z (k+1)))
    have hm := block_subgradient hm₁' hm₂'
    rw [he] at hm
    exact add_smooth_subgradient hm (hH (z (k+1))).hasGradientAt
  have hx : ‖(z (k+1)).fst-(z k).fst‖ ≤ ‖z (k+1)-z k‖ :=
    WithLp.norm_fst_le E (z (k+1)-z k)
  have hy : ‖(z (k+1)).snd-(z k).snd‖ ≤ ‖z (k+1)-z k‖ :=
    WithLp.norm_snd_le E (z (k+1)-z k)
  have hn₁ : ‖(c k)⁻¹ • ((z k).fst-(z (k+1)).fst)‖ ≤ m⁻¹ * ‖z (k+1)-z k‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hck),norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left hx (inv_pos.mpr hck).le).trans
      (mul_le_mul_of_nonneg_right hic (norm_nonneg _))
  have hn₂ : ‖(d k)⁻¹ • ((z k).snd-(z (k+1)).snd)‖ ≤ m⁻¹ * ‖z (k+1)-z k‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hdk),norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left hy (inv_pos.mpr hdk).le).trans
      (mul_le_mul_of_nonneg_right hid (norm_nonneg _))
  have hg₁ : ‖G₁ (z (k+1))-G₁ (z k)‖ ≤ (L:ℝ)*‖z (k+1)-z k‖ := hfirst.norm_sub_le _ _
  have hg₂ : ‖G₂ (z (k+1))-G₂ w‖ ≤ (L:ℝ)*‖z (k+1)-z k‖ := by
    have h := hsecond.norm_sub_le (z (k+1)) w
    have he : ‖z (k+1)-w‖ = ‖(z (k+1)).snd-(z k).snd‖ := by
      have hw : z (k+1)-w = WithLp.toLp 2 ((0:E),(z (k+1)).snd-(z k).snd) := by
        apply (WithLp.equiv 2 (E × F)).injective
        ext <;> simp [w,WithLp.equiv]
      rw [hw]
      simp
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_left hy L.coe_nonneg)
  have hv₁ : ‖v.fst‖ ≤ (m⁻¹+(L:ℝ))*‖z (k+1)-z k‖ := by
    have he : v.fst = (c k)⁻¹ • ((z k).fst-(z (k+1)).fst)+(G₁ (z (k+1))-G₁ (z k)) := by
      change a₁+(gradient H (z (k+1))).fst = _
      rw [WithLp.gradient_fst_eq_slice hH]
      dsimp [a₁,G₁]; abel
    rw [he]
    have h := norm_add_le ((c k)⁻¹ • ((z k).fst-(z (k+1)).fst)) (G₁ (z (k+1))-G₁ (z k))
    nlinarith
  have hv₂ : ‖v.snd‖ ≤ (m⁻¹+(L:ℝ))*‖z (k+1)-z k‖ := by
    have he : v.snd = (d k)⁻¹ • ((z k).snd-(z (k+1)).snd)+(G₂ (z (k+1))-G₂ w) := by
      change a₂+(gradient H (z (k+1))).snd = _
      rw [WithLp.gradient_snd_eq_slice hH]
      dsimp [a₂,G₂]; abel
    rw [he]
    have h := norm_add_le ((d k)⁻¹ • ((z k).snd-(z (k+1)).snd)) (G₂ (z (k+1))-G₂ w)
    nlinarith
  have h := l2_norm_le_coordinate_sum v
  nlinarith

/- A Fréchet subgradient at the new iterate is controlled by the preceding step.
Every positive step is allowed; no small-step condition is needed for this bound. -/
theorem IsOrbit.exists_frechet_subgradient_bound
    (horbit : IsOrbit f g H (fun _ => t) (fun _ => t) z)
    (hH : Differentiable ℝ H) (hLip : LipschitzWith L (gradient H)) (ht : 0 < t) :
    ∃ b : ℝ, 0 < b ∧ ∀ k, ∃ v ∈ innerProductFrechetSubdifferentialAt
      (objective f g H) (z (k+1)), ‖v‖ ≤ b * ‖z (k+1)-z k‖ := by
  exact horbit.exists_frechet_subgradient_bound_of_block_steps hH hLip ht
    (fun _ => le_rfl) (fun _ => le_rfl)

/- Separate positive block steps give their exact signed descent coefficients.
The second block uses the newly updated first block, as required by `IsOrbit`. -/
theorem IsOrbit.descent_with_block_steps {c d : ℕ → ℝ}
    (horbit : IsOrbit f g H c d z)
    (hH : Differentiable ℝ H) (hLip : LipschitzWith L (gradient H))
    (k : ℕ) (hc : 0 < c k) (hdpos : 0 < d k) :
    (1/c k-(L:ℝ))/2 * ‖(z (k+1)).fst-(z k).fst‖^2 +
      (1/d k-(L:ℝ))/2 * ‖(z (k+1)).snd-(z k).snd‖^2 ≤
      objective f g H (z k)-objective f g H (z (k+1)) := by
  have hdiff := hH.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.differentiable
  have hfst (y : F) : LipschitzWith L (gradient (fun x => H (WithLp.toLp 2 (x,y)))) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x₁ x₂
    have h := (WithLp.lipschitzWith_gradient_fst_slice hH hLip).norm_sub_le
      (WithLp.toLp 2 (x₁,y)) (WithLp.toLp 2 (x₂,y))
    simpa only [WithLp.fst,WithLp.snd,WithLp.ofLp_toLp,
      ←WithLp.toLp_sub,Prod.mk_sub_mk,sub_self,WithLp.norm_toLp_fst] using h
  have hsnd (x : E) : LipschitzWith L (gradient (fun y => H (WithLp.toLp 2 (x,y)))) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro y₁ y₂
    have h := (WithLp.lipschitzWith_gradient_snd_slice hH hLip).norm_sub_le
      (WithLp.toLp 2 (x,y₁)) (WithLp.toLp 2 (x,y₂))
    simpa only [WithLp.fst,WithLp.snd,WithLp.ofLp_toLp,
      ←WithLp.toLp_sub,Prod.mk_sub_mk,sub_self,WithLp.norm_toLp_snd] using h
  have h₁ : H (WithLp.toLp 2 ((z (k+1)).fst,(z k).snd)) + f (z (k+1)).fst ≤
      H (z k) + f (z k).fst - ((1/c k-(L:ℝ))/2)*‖(z (k+1)).fst-(z k).fst‖^2 := by
    let h : E → ℝ := fun x => H (WithLp.toLp 2 (x,(z k).snd))
    have hd : Differentiable ℝ h := hdiff.comp (differentiable_id.prodMk (differentiable_const _))
    have hm := ((is_l_smooth_on_iff_lipschitzOnWith_gradient.mpr
      ⟨fun x _ => (hd x),lipschitzOnWith_univ.mpr (hfst (z k).snd)⟩ :
        is_l_smooth_on h univ L).upper_bound convex_univ (mem_univ (z k).fst)
          (mem_univ (z (k+1)).fst))
    rw [(hd _).hasGradientAt.hasFDerivAt.fderiv,toDual_apply_apply] at hm
    have hp := proximal_descent_of_quadratic_upper_model hc (horbit.1 k) hm
    convert! hp using 1
  have h₂ : H (z (k+1)) + g (z (k+1)).snd ≤
      H (WithLp.toLp 2 ((z (k+1)).fst,(z k).snd)) + g (z k).snd -
        ((1/d k-(L:ℝ))/2)*‖(z (k+1)).snd-(z k).snd‖^2 := by
    let h : F → ℝ := fun y => H (WithLp.toLp 2 ((z (k+1)).fst,y))
    have hd : Differentiable ℝ h := hdiff.comp ((differentiable_const _).prodMk differentiable_id)
    have hm := ((is_l_smooth_on_iff_lipschitzOnWith_gradient.mpr
      ⟨fun y _ => (hd y),lipschitzOnWith_univ.mpr (hsnd (z (k+1)).fst)⟩ :
        is_l_smooth_on h univ L).upper_bound convex_univ (mem_univ (z k).snd)
          (mem_univ (z (k+1)).snd))
    rw [(hd _).hasGradientAt.hasFDerivAt.fderiv,toDual_apply_apply] at hm
    have hp := proximal_descent_of_quadratic_upper_model hdpos (horbit.2 k) hm
    convert! hp using 1
  dsimp [objective]
  nlinarith [h₁,h₂]

/- The fixed-step coefficient specializes the separate-block estimate. -/
theorem IsOrbit.descent_with_coefficient
    (horbit : IsOrbit f g H (fun _ => t) (fun _ => t) z)
    (hH : Differentiable ℝ H) (hLip : LipschitzWith L (gradient H))
    (ht : 0 < t) (k : ℕ) :
    (1/t-(L:ℝ))/2 * ‖z (k+1)-z k‖^2 ≤
      objective f g H (z k)-objective f g H (z (k+1)) := by
  have h := horbit.descent_with_block_steps hH hLip k ht ht
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.sub_fst,WithLp.sub_snd]
  nlinarith

/- Uniform upper bounds on variable block steps give a uniform descent constant.
No positive lower bound on the steps is needed for this energy estimate. -/
theorem IsOrbit.sufficient_descent_of_block_steps {c d : ℕ → ℝ} {T : ℝ}
    (horbit : IsOrbit f g H c d z)
    (hH : Differentiable ℝ H) (hLip : LipschitzWith L (gradient H))
    (hc : ∀ k, 0 < c k) (hd : ∀ k, 0 < d k)
    (hcT : ∀ k, c k ≤ T) (hdT : ∀ k, d k ≤ T) (hT : T*L < 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ k, a * ‖z (k+1)-z k‖^2 ≤
      objective f g H (z k)-objective f g H (z (k+1)) := by
  have hpos : 0 < T := lt_of_lt_of_le (hc 0) (hcT 0)
  have hcoef : 0 < (1/T-(L:ℝ))/2 := by
    have hh : (L:ℝ) < 1/T := (lt_div_iff₀ hpos).mpr (by nlinarith)
    linarith
  refine ⟨_,hcoef,fun k => ?_⟩
  have h := horbit.descent_with_block_steps hH hLip k (hc k) (hd k)
  have h₁ : 1/T ≤ 1/c k := one_div_le_one_div_of_le (hc k) (hcT k)
  have h₂ : 1/T ≤ 1/d k := one_div_le_one_div_of_le (hd k) (hdT k)
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.sub_fst,WithLp.sub_snd]
  nlinarith [sq_nonneg ‖(z (k+1)).fst-(z k).fst‖,
    sq_nonneg ‖(z (k+1)).snd-(z k).snd‖]

/- Variable-step energy descent and an orbitwise lower bound imply square summability. -/
theorem IsOrbit.summable_step_squares_of_block_steps {c d : ℕ → ℝ} {T : ℝ}
    (horbit : IsOrbit f g H c d z)
    (hH : Differentiable ℝ H) (hLip : LipschitzWith L (gradient H))
    (hc : ∀ k, 0 < c k) (hd : ∀ k, 0 < d k)
    (hcT : ∀ k, c k ≤ T) (hdT : ∀ k, d k ≤ T) (hT : T*L < 1)
    (hlower : BddBelow (range (fun n => objective f g H (z n)))) :
    Summable (fun k => ‖z (k+1)-z k‖^2) := by
  obtain ⟨a,ha,hd⟩ := horbit.sufficient_descent_of_block_steps hH hLip hc hd hcT hdT hT
  obtain ⟨v,hv⟩ := hlower
  have hs := Real.summable_of_nonneg_of_le_sub
    (fun n => hv (mem_range_self n))
    (fun n => mul_nonneg ha.le (sq_nonneg ‖z (n+1)-z n‖)) hd
  exact (summable_mul_left_iff ha.ne').mp hs

/- A fixed-step BCD orbit has a strictly positive quadratic descent coefficient. -/
theorem IsOrbit.sufficient_descent (horbit : IsOrbit f g H (fun _ => t) (fun _ => t) z)
    (hH : Differentiable ℝ H) (hLip : LipschitzWith L (gradient H))
    (ht : 0 < t) (hstep : t * L < 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ k, a * ‖z (k+1)-z k‖^2 ≤
      objective f g H (z k)-objective f g H (z (k+1)) := by
  have hc : 0 < (1/t-(L:ℝ))/2 := by
    have hh : (L:ℝ) < 1/t := (lt_div_iff₀ ht).mpr (by nlinarith)
    linarith
  exact ⟨_,hc,horbit.descent_with_coefficient hH hLip ht⟩

/- Square summability follows from descent and a lower bound on the objective. -/
theorem IsOrbit.summable_step_squares (horbit : IsOrbit f g H (fun _ => t) (fun _ => t) z)
    (hH : Differentiable ℝ H) (hLip : LipschitzWith L (gradient H))
    (ht : 0 < t) (hstep : t * L < 1)
    (hlower : BddBelow (range (fun n => objective f g H (z n)))) :
    Summable (fun k => ‖z (k+1)-z k‖^2) := by
  exact horbit.summable_step_squares_of_block_steps hH hLip (fun _ => ht) (fun _ => ht)
    (fun _ => le_rfl) (fun _ => le_rfl) hstep hlower

private theorem previous_subseq_tendsto {X : Type*} [NormedAddCommGroup X]
    {u : ℕ → X} {p : X} {α : ℕ → ℕ}
    (hstep : Tendsto (fun k => ‖u (k+1)-u k‖) atTop (𝓝 0))
    (hα : StrictMono α) (hconv : Tendsto (u ∘ α) atTop (𝓝 p)) :
    Tendsto (fun n => u (α n-1)) atTop (𝓝 p) := by
  have hidx : Tendsto (fun n => α n-1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hα.tendsto_atTop.eventually_ge_atTop (b+1)] with n hn
    omega
  have hd := (tendsto_zero_iff_norm_tendsto_zero.mpr hstep).comp hidx
  have hd' : Tendsto (fun n => u (α n)-u (α n-1)) atTop (𝓝 0) :=
    hd.congr' (by
      filter_upwards [hα.tendsto_atTop.eventually_ge_atTop 1] with n hn
      simp only [Function.comp_def,Nat.sub_add_cancel hn])
  simpa only [Function.comp_def,sub_sub_cancel,sub_zero] using hconv.sub hd'

private theorem scaled_center_bound_of_tendsto {ι X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {l : Filter ι}
    {u v : ι → X} {p q : X} {t : ι → ℝ} {m : ℝ}
    (hu : Tendsto u l (𝓝 p)) (hv : Tendsto v l (𝓝 q)) (hm : 0 < m)
    (ht : ∀ n, m ≤ t n) :
    ∃ M : ℝ, ∀ᶠ n in l, ‖p-(u n-t n • v n)‖ ≤ M*t n := by
  refine ⟨m⁻¹+(‖q‖+1),?_⟩
  have h₁ : ∀ᶠ n in l, ‖p-u n‖ < 1 := by
    have hh : Tendsto (fun n => ‖p-u n‖) l (𝓝 0) := by simpa using ((tendsto_const_nhds : Tendsto (fun _ : ι => p) l (𝓝 p)).sub hu).norm
    exact hh.eventually (eventually_lt_nhds zero_lt_one)
  have h₂ : ∀ᶠ n in l, ‖v n‖ < ‖q‖+1 := hv.norm.eventually (eventually_lt_nhds (lt_add_one _))
  filter_upwards [h₁,h₂] with n hn hvn
  have htn : 0 < t n := lt_of_lt_of_le hm (ht n)
  have hscaled : 1 ≤ m⁻¹*t n := by
    have h := mul_le_mul_of_nonneg_left (ht n) (inv_nonneg.mpr hm.le)
    simpa only [inv_mul_cancel₀ hm.ne'] using h
  rw [show p-(u n-t n • v n) = (p-u n)+t n • v n by abel]
  have hnorm := norm_add_le (p-u n) (t n • v n)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos htn] at hnorm
  nlinarith

/- Vanishing steps force convergence of both nonsmooth block values along a
convergent subsequence. Lower semicontinuity is needed only at its limit. -/
theorem IsOrbit.tendsto_values_subseq_of_block_steps {c d : ℕ → ℝ} {m : ℝ}
    (horbit : IsOrbit f g H c d z)
    (hH : Differentiable ℝ H) (hLip : LipschitzWith L (gradient H))
    (hm : 0 < m) (hc : ∀ k, m ≤ c k) (hd : ∀ k, m ≤ d k) {α : ℕ → ℕ} {p : WithLp 2 (E × F)}
    (hf : LowerSemicontinuousAt f p.fst) (hg : LowerSemicontinuousAt g p.snd)
    (hstep : Tendsto (fun k => ‖z (k+1)-z k‖) atTop (𝓝 0))
    (hα : StrictMono α) (hconv : Tendsto (z ∘ α) atTop (𝓝 p)) :
    Tendsto (fun n => f (z (α n)).fst) atTop (𝓝 (f p.fst)) ∧
      Tendsto (fun n => g (z (α n)).snd) atTop (𝓝 (g p.snd)) ∧
      Tendsto (fun n => objective f g H (z (α n))) atTop (𝓝 (objective f g H p)) := by
  have hprev := previous_subseq_tendsto hstep hα hconv
  have hx := ((WithLp.fstL 2 ℝ E F).continuous.tendsto p).comp hconv
  have hy := ((WithLp.sndL 2 ℝ E F).continuous.tendsto p).comp hconv
  have hxp := ((WithLp.fstL 2 ℝ E F).continuous.tendsto p).comp hprev
  have hyp := ((WithLp.sndL 2 ℝ E F).continuous.tendsto p).comp hprev
  have hgrad₁ := ((WithLp.lipschitzWith_gradient_fst_slice hH hLip).continuous.tendsto p).comp hprev
  obtain ⟨M₁,ha₁⟩ := scaled_center_bound_of_tendsto hxp hgrad₁ hm (fun n => hc (α n-1))
  have hfv : Tendsto (fun n => f (z (α n)).fst) atTop (𝓝 (f p.fst)) := by
    apply tendsto_value_of_eventually_mem_prox_of_scaled_center_bound hf hx
      (Eventually.of_forall (fun n => lt_of_lt_of_le hm (hc (α n-1)))) ha₁
    filter_upwards [hα.tendsto_atTop.eventually_ge_atTop 1] with n hn
    simpa only [Nat.sub_add_cancel hn] using! horbit.1 (α n-1)
  have hhybrid : Tendsto (fun n => WithLp.toLp 2 ((z (α n)).fst,(z (α n-1)).snd))
      atTop (𝓝 p) := by
    exact ((WithLp.prod_continuous_toLp 2 E F).tendsto (p.fst,p.snd)).comp (hx.prodMk_nhds hyp)
  have hgrad₂ := ((WithLp.lipschitzWith_gradient_snd_slice hH hLip).continuous.tendsto p).comp hhybrid
  obtain ⟨M₂,ha₂⟩ := scaled_center_bound_of_tendsto hyp hgrad₂ hm (fun n => hd (α n-1))
  have hgv : Tendsto (fun n => g (z (α n)).snd) atTop (𝓝 (g p.snd)) := by
    apply tendsto_value_of_eventually_mem_prox_of_scaled_center_bound hg hy
      (Eventually.of_forall (fun n => lt_of_lt_of_le hm (hd (α n-1)))) ha₂
    filter_upwards [hα.tendsto_atTop.eventually_ge_atTop 1] with n hn
    simpa only [Nat.sub_add_cancel hn,WithLp.fst,WithLp.snd,WithLp.ofLp_toLp]
      using! horbit.2 (α n-1)
  exact ⟨hfv,hgv,(hfv.add hgv).add ((hH.continuous.tendsto p).comp hconv)⟩

/- Vanishing steps force convergence of both nonsmooth block values along a
convergent subsequence. Lower semicontinuity is needed only at its limit. -/
theorem IsOrbit.tendsto_values_subseq
    (horbit : IsOrbit f g H (fun _ => t) (fun _ => t) z)
    (hH : Differentiable ℝ H) (hLip : LipschitzWith L (gradient H))
    (ht : 0 < t) {α : ℕ → ℕ} {p : WithLp 2 (E × F)}
    (hf : LowerSemicontinuousAt f p.fst) (hg : LowerSemicontinuousAt g p.snd)
    (hstep : Tendsto (fun k => ‖z (k+1)-z k‖) atTop (𝓝 0))
    (hα : StrictMono α) (hconv : Tendsto (z ∘ α) atTop (𝓝 p)) :
    Tendsto (fun n => f (z (α n)).fst) atTop (𝓝 (f p.fst)) ∧
      Tendsto (fun n => g (z (α n)).snd) atTop (𝓝 (g p.snd)) ∧
      Tendsto (fun n => objective f g H (z (α n))) atTop (𝓝 (objective f g H p)) := by
  exact horbit.tendsto_values_subseq_of_block_steps hH hLip ht
    (fun _ => le_rfl) (fun _ => le_rfl) hf hg hstep hα hconv

/- Every cluster point is limiting-critical when steps vanish. This conclusion
needs neither a KL assumption nor compactness of the entire orbit. -/
theorem IsOrbit.isCritical_of_mapClusterPt_of_block_steps {c d : ℕ → ℝ} {m : ℝ}
    (horbit : IsOrbit f g H c d z)
    (hH : Differentiable ℝ H) (hLip : LipschitzWith L (gradient H))
    (hm : 0 < m) (hc : ∀ k, m ≤ c k) (hd : ∀ k, m ≤ d k) {p : WithLp 2 (E × F)}
    (hf : LowerSemicontinuousAt f p.fst) (hg : LowerSemicontinuousAt g p.snd)
    (hstep : Tendsto (fun k => ‖z (k+1)-z k‖) atTop (𝓝 0))
    (hp : MapClusterPt p atTop z) :
    0 ∈ innerProductLimitingSubdifferentialAt (objective f g H) p := by
  obtain ⟨α,hα,hconv⟩ := hp.tendsto_subseq
  obtain ⟨r,hr,hbound⟩ := horbit.exists_frechet_subgradient_bound_of_block_steps hH hLip hm hc hd
  let v := fun n => Classical.choose (hbound (α (n+1)-1))
  have hpos (n : ℕ) : 1 ≤ α (n+1) := by have hh : n+1 ≤ α (n+1) := hα.id_le (n+1); omega
  have hmember (n : ℕ) : v n ∈ innerProductFrechetSubdifferentialAt (objective f g H)
      (z (α (n+1))) ∧ ‖v n‖ ≤ r * ‖z (α (n+1))-z (α (n+1)-1)‖ := by
    simpa only [v,Nat.sub_add_cancel (hpos n)] using Classical.choose_spec (hbound (α (n+1)-1))
  have hidx : Tendsto (fun n => α (n+1)-1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    have hh : n+1 ≤ α (n+1) := hα.id_le (n+1)
    omega
  have hdelta : Tendsto (fun n => ‖z (α (n+1))-z (α (n+1)-1)‖) atTop (𝓝 0) :=
    (hstep.comp hidx).congr' (Eventually.of_forall (fun n => by
      simp only [Function.comp_def,Nat.sub_add_cancel (hpos n)]))
  have hv : Tendsto v atTop (𝓝 0) := squeeze_zero_norm (fun n => (hmember n).2)
    (by simpa only [mul_zero] using hdelta.const_mul r)
  refine ⟨fun n => z (α (n+1)),?_,?_,v,hv,fun n => (hmember n).1⟩
  · exact (tendsto_add_atTop_iff_nat 1).mpr hconv
  · exact (tendsto_add_atTop_iff_nat 1).mpr
      (horbit.tendsto_values_subseq_of_block_steps hH hLip hm hc hd hf hg hstep hα hconv).2.2

/- Every cluster point is limiting-critical when steps vanish. This conclusion
needs neither a KL assumption nor compactness of the entire orbit. -/
theorem IsOrbit.isCritical_of_mapClusterPt
    (horbit : IsOrbit f g H (fun _ => t) (fun _ => t) z)
    (hH : Differentiable ℝ H) (hLip : LipschitzWith L (gradient H))
    (ht : 0 < t) {p : WithLp 2 (E × F)}
    (hf : LowerSemicontinuousAt f p.fst) (hg : LowerSemicontinuousAt g p.snd)
    (hstep : Tendsto (fun k => ‖z (k+1)-z k‖) atTop (𝓝 0))
    (hp : MapClusterPt p atTop z) :
    0 ∈ innerProductLimitingSubdifferentialAt (objective f g H) p := by
  exact horbit.isCritical_of_mapClusterPt_of_block_steps hH hLip ht
    (fun _ => le_rfl) (fun _ => le_rfl) hf hg hstep hp

/- Under the KL condition, a bounded BCD orbit has finite total length. -/
theorem IsOrbit.summable_steps_of_block_steps {c d : ℕ → ℝ} {m T : ℝ}
    (horbit : IsOrbit f g H c d z)
    (hf : ∀ p, MapClusterPt p atTop z → LowerSemicontinuousAt f p.fst)
    (hg : ∀ p, MapClusterPt p atTop z → LowerSemicontinuousAt g p.snd)
    (hH : Differentiable ℝ H) (hLip : LipschitzWith L (gradient H))
    (hm : 0 < m) (hc : ∀ k, m ≤ c k) (hd : ∀ k, m ≤ d k)
    (hcT : ∀ k, c k ≤ T) (hdT : ∀ k, d k ≤ T) (hT : T*L < 1)
    (hcompact : IsCompact (closure (range z)))
    (hKL : ∀ p, MapClusterPt p atTop z →
      HasKLAt (objective f g H)
        (fun q => Metric.infEDist 0 (innerProductLimitingSubdifferentialAt (objective f g H) q)) p)
    (hlower : BddBelow (range (fun n => objective f g H (z n)))) :
    Summable (fun k => ‖z (k+1)-z k‖) := by
  obtain ⟨a,ha,hdescent⟩ := horbit.sufficient_descent_of_block_steps hH hLip
    (fun k => lt_of_lt_of_le hm (hc k)) (fun k => lt_of_lt_of_le hm (hd k)) hcT hdT hT
  obtain ⟨b,hb,hbound⟩ := horbit.exists_frechet_subgradient_bound_of_block_steps hH hLip hm hc hd
  have hvanish : Tendsto (fun k => ‖z (k+1)-z k‖) atTop (𝓝 0) := by
    simpa using (horbit.summable_step_squares_of_block_steps hH hLip
      (fun k => lt_of_lt_of_le hm (hc k)) (fun k => lt_of_lt_of_le hm (hd k)) hcT hdT hT hlower).tendsto_atTop_zero.sqrt
  have hmono : Antitone (fun n => objective f g H (z n)) := antitone_nat_of_succ_le (fun n => by
    have h := hdescent n
    have hp := mul_nonneg ha.le (sq_nonneg ‖z (n+1)-z n‖)
    linarith)
  have hvalue := tendsto_atTop_ciInf hmono hlower
  have hcluster (p : WithLp 2 (E × F)) (hp : MapClusterPt p atTop z) :
      objective f g H p = ⨅ n, objective f g H (z n) := by
    obtain ⟨α,hα,hconv⟩ := hp.tendsto_subseq
    exact tendsto_nhds_unique
      (horbit.tendsto_values_subseq_of_block_steps hH hLip hm hc hd (hf p hp) (hg p hp) hvanish hα hconv).2.2
      (hvalue.comp hα.tendsto_atTop)
  have hslope (n : ℕ) : Metric.infEDist 0
      (innerProductLimitingSubdifferentialAt (objective f g H) (z (n+1))) ≤
      ENNReal.ofReal (b*dist (z (n+1)) (z n)) := by
    obtain ⟨v,hv,hn⟩ := hbound n
    have hm := innerProductFrechetSubdifferentialAt_subset_limiting
      (objective f g H) (z (n+1)) hv
    have h := Metric.infEDist_le_edist_of_mem (x := (0 : WithLp 2 (E × F))) hm
    rw [edist_dist,dist_zero_left] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (by simpa only [dist_eq_norm] using hn))
  have hs := summable_dist_of_kl_of_compact hcompact ha hb.le
    (fun n => by simpa only [dist_eq_norm] using hdescent n) hslope hvalue hcluster
    hKL
  simpa only [dist_eq_norm] using hs

/- Under the KL condition, a bounded BCD orbit has finite total length. -/
theorem IsOrbit.summable_steps
    (horbit : IsOrbit f g H (fun _ => t) (fun _ => t) z)
    (hf : ∀ p, MapClusterPt p atTop z → LowerSemicontinuousAt f p.fst)
    (hg : ∀ p, MapClusterPt p atTop z → LowerSemicontinuousAt g p.snd)
    (hH : Differentiable ℝ H) (hLip : LipschitzWith L (gradient H))
    (ht : 0 < t) (hstep : t * L < 1)
    (hcompact : IsCompact (closure (range z)))
    (hKL : ∀ p, MapClusterPt p atTop z →
      HasKLAt (objective f g H)
        (fun q => Metric.infEDist 0 (innerProductLimitingSubdifferentialAt (objective f g H) q)) p)
    (hlower : BddBelow (range (fun n => objective f g H (z n)))) :
    Summable (fun k => ‖z (k+1)-z k‖) := by
  exact horbit.summable_steps_of_block_steps hf hg hH hLip ht
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) hstep
    hcompact hKL hlower

/- A compact variable-step BCD orbit converges to a limiting-critical point.
The convergence and criticality refer to the same limit. -/
theorem IsOrbit.tendsto_critical_of_block_steps {c d : ℕ → ℝ} {m T : ℝ}
    (horbit : IsOrbit f g H c d z)
    (hf : ∀ p, MapClusterPt p atTop z → LowerSemicontinuousAt f p.fst)
    (hg : ∀ p, MapClusterPt p atTop z → LowerSemicontinuousAt g p.snd)
    (hH : Differentiable ℝ H) (hLip : LipschitzWith L (gradient H))
    (hm : 0 < m) (hc : ∀ k, m ≤ c k) (hd : ∀ k, m ≤ d k)
    (hcT : ∀ k, c k ≤ T) (hdT : ∀ k, d k ≤ T) (hT : T*L < 1)
    (hcompact : IsCompact (closure (range z)))
    (hKL : ∀ p, MapClusterPt p atTop z →
      HasKLAt (objective f g H)
        (fun q => Metric.infEDist 0 (innerProductLimitingSubdifferentialAt (objective f g H) q)) p)
    (hlower : BddBelow (range (fun n => objective f g H (z n)))) :
    ∃ p, Tendsto z atTop (𝓝 p) ∧
      0 ∈ innerProductLimitingSubdifferentialAt (objective f g H) p := by
  have hs := horbit.summable_steps_of_block_steps hf hg hH hLip hm hc hd hcT hdT hT hcompact hKL hlower
  have hdist : Summable (fun n => dist (z n) (z (n+1))) := by
    simpa only [dist_eq_norm'] using hs
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist)
  refine ⟨p,hp,?_⟩
  have hcluster : MapClusterPt p atTop z := ClusterPt.of_le_nhds hp
  apply horbit.isCritical_of_mapClusterPt_of_block_steps hH hLip hm hc hd (hf p hcluster) (hg p hcluster)
  · simpa using (horbit.summable_step_squares_of_block_steps hH hLip
      (fun k => lt_of_lt_of_le hm (hc k)) (fun k => lt_of_lt_of_le hm (hd k)) hcT hdT hT hlower).tendsto_atTop_zero.sqrt
  · exact ClusterPt.of_le_nhds hp
/- A bounded fixed-step BCD orbit converges to a limiting-critical point.
The convergence and criticality refer to the same limit. -/
theorem IsOrbit.tendsto_critical
    (horbit : IsOrbit f g H (fun _ => t) (fun _ => t) z)
    (hf : ∀ p, MapClusterPt p atTop z → LowerSemicontinuousAt f p.fst)
    (hg : ∀ p, MapClusterPt p atTop z → LowerSemicontinuousAt g p.snd)
    (hH : Differentiable ℝ H) (hLip : LipschitzWith L (gradient H))
    (ht : 0 < t) (hstep : t * L < 1)
    (hcompact : IsCompact (closure (range z)))
    (hKL : ∀ p, MapClusterPt p atTop z →
      HasKLAt (objective f g H)
        (fun q => Metric.infEDist 0 (innerProductLimitingSubdifferentialAt (objective f g H) q)) p)
    (hlower : BddBelow (range (fun n => objective f g H (z n)))) :
    ∃ p, Tendsto z atTop (𝓝 p) ∧
      0 ∈ innerProductLimitingSubdifferentialAt (objective f g H) p := by
  exact horbit.tendsto_critical_of_block_steps hf hg hH hLip ht
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) hstep
    hcompact hKL hlower

/- Local square-root KL control upgrades convergence of a variable block-step
orbit to a geometric tail rate at the same limit. Value convergence is derived
from the proximal updates and lower semicontinuity at that limit. The rate uses
the positive descent and relative-error constants supplied by the existing BCD
estimates; the finite prefix is not required to lie in the KL neighbourhood. -/
theorem IsOrbit.geometric_tail_of_tendsto_of_block_steps
    {c d : ℕ → ℝ} {m T A η : ℝ} {p : WithLp 2 (E × F)} {U : Set (WithLp 2 (E × F))}
    (horbit : IsOrbit f g H c d z)
    (hH : Differentiable ℝ H) (hLip : LipschitzWith L (gradient H))
    (hm : 0 < m) (hc : ∀ k, m ≤ c k) (hd : ∀ k, m ≤ d k)
    (hcT : ∀ k, c k ≤ T) (hdT : ∀ k, d k ≤ T) (hT : T*L < 1)
    (hf : LowerSemicontinuousAt f p.fst) (hg : LowerSemicontinuousAt g p.snd)
    (hp : Tendsto z atTop (𝓝 p)) (hU : U ∈ 𝓝 p) (hη : 0 < η) (hA : 0 < A)
    (hKL : ∀ w ∈ U, objective f g H p < objective f g H w →
      objective f g H w < objective f g H p+η →
      1 ≤ ENNReal.ofReal (A/(2*Real.sqrt (objective f g H w-objective f g H p)))*
        Metric.infEDist 0 (innerProductLimitingSubdifferentialAt (objective f g H) w)) :
    ∃ μ β : ℝ, 0 < μ ∧ 0 < β ∧
      let r := A^2*β^2/(4*μ+A^2*β^2)
      0 ≤ r ∧ r < 1 ∧ ∃ N : ℕ,
        (∀ n, objective f g H (z (N+n))-objective f g H p ≤
          (objective f g H (z N)-objective f g H p)*r^n) ∧
        ∀ n, ‖z (N+n)-p‖ ≤
          Real.sqrt ((objective f g H (z N)-objective f g H p)/μ)*
            (Real.sqrt r)^n/(1-Real.sqrt r) := by
  obtain ⟨μ,hμ,hdescent⟩ := horbit.sufficient_descent_of_block_steps hH hLip
    (fun k => lt_of_lt_of_le hm (hc k)) (fun k => lt_of_lt_of_le hm (hd k)) hcT hdT hT
  obtain ⟨β,hβ,hbound⟩ := horbit.exists_frechet_subgradient_bound_of_block_steps hH hLip hm hc hd
  have hstep : Tendsto (fun k => ‖z (k+1)-z k‖) atTop (𝓝 0) := by
    have hh := (hp.comp (tendsto_add_atTop_nat 1)).sub hp
    simpa only [sub_self,norm_zero] using! hh.norm
  have hvalue : Tendsto (fun n => objective f g H (z n)) atTop (𝓝 (objective f g H p)) := by
    simpa only [Function.comp_def,Function.id_def] using
      (horbit.tendsto_values_subseq_of_block_steps hH hLip hm hc hd hf hg hstep
        (show StrictMono (fun n : ℕ => n) from strictMono_id) hp).2.2
  have hmono : Antitone (fun n => objective f g H (z n)) := antitone_nat_of_succ_le (fun n => by
    have hh := hdescent n
    have hn := mul_nonneg hμ.le (sq_nonneg ‖z (n+1)-z n‖)
    linarith)
  have hge (n : ℕ) : objective f g H p ≤ objective f g H (z n) :=
    hmono.le_of_tendsto hvalue n
  have hslope (n : ℕ) : Metric.infEDist 0
      (innerProductLimitingSubdifferentialAt (objective f g H) (z (n+1))) ≤
      ENNReal.ofReal (β*dist (z (n+1)) (z n)) := by
    obtain ⟨v,hv,hn⟩ := hbound n
    have hh := Metric.infEDist_le_edist_of_mem (x := (0 : WithLp 2 (E × F)))
      (innerProductFrechetSubdifferentialAt_subset_limiting (objective f g H) (z (n+1)) hv)
    rw [edist_dist,dist_zero_left] at hh
    exact hh.trans (ENNReal.ofReal_le_ofReal (by simpa only [dist_eq_norm] using hn))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hp.eventually hU).and
    (hvalue.eventually_lt_const (by linarith : objective f g H p < objective f g H p+η)))
  obtain ⟨hr0,hr1,henergy,q,hq,hqdist⟩ := tendsto_geometric_of_sqrt_kl_descent_tail
    (z := z) (e := fun n => objective f g H (z n)-objective f g H p)
    (slope := fun n => Metric.infEDist 0
      (innerProductLimitingSubdifferentialAt (objective f g H) (z n))) N hμ hβ.le hA
    (fun n _ => sub_nonneg.mpr (hge n))
    (fun n _ => by simpa only [dist_eq_norm,sub_sub_sub_cancel_right] using hdescent n)
    (fun n _ => hslope n)
    (fun n hn hpos => hKL (z (n+1)) (hN (n+1) (by omega)).1
      (by linarith) (hN (n+1) (by omega)).2)
  have heq : q=p := tendsto_nhds_unique hq hp
  subst q
  exact ⟨μ,β,hμ,hβ,hr0,hr1,N,henergy,fun n => by
    simpa only [dist_eq_norm] using hqdist n⟩

end
end BCD

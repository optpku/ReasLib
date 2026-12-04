/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/
module
public import ReasLib.Optimization.Algorithms.MirrorDescent.Iteration
public import ReasLib.Optimization.Algorithms.MirrorDescent.Stepsize
public import ReasLib.Optimization.Algorithms.MirrorDescent.StepBounds
public import ReasLib.Optimization.Algorithms.Subgradient.Convergence
public import ReasLib.Optimization.BestValue
public import ReasLib.Analysis.Convex.Subdifferential.ContinuousSum
public import ReasLib.Analysis.Convex.Subdifferential.Within.Calculus
public import ReasLib.Analysis.Convex.Subdifferential.Within.Basic
public import ReasLib.Analysis.Convex.Subdifferential.Lipschitz
public import ReasLib.Analysis.Convex.StrongConvex
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Best-value convergence for mirror descent

For constrained mirror descent, telescoping Bregman divergences
bounds the weighted sum of objective gaps by the initial divergence
to a minimizer plus a squared-step correction involving subgradient
norms. The ratio of the squared-step sum to the step sum controls
convergence of the running-best value. The predefined and adaptive
schedules give explicit bounds of order `log k / √k`.

For finite-valued composite objectives, the Mirror-C update gives
a one-step Bregman inequality. The best objective values converge
to the minimum when step sizes tend to zero and their sum diverges,
including for the predefined inverse-square-root schedule.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 9.
-/

public section
noncomputable section
open Set Filter Topology Finset
open scoped BigOperators Pointwise
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real-valued Bregman divergence of a differentiable mirror potential.
This definition concerns finite-valued potentials; it does not apply `toReal` to
an arbitrary extended-real function. -/
@[expose] def mirrorDivergence (ω : E → ℝ) (z x : E) : ℝ :=
  ω z-ω x-fderiv ℝ ω x (z-x)

/-- A real-valued Mirror-C trajectory supplies the nonsmooth update support.
The support is derived from the minimization clause and the continuous-dual sum
rule; no first-order optimality equation is assumed of the trajectory. -/
theorem is_mirror_c_trajectory.subgradient_update_real
    {f g ω : E → ℝ} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f.toEReal g.toEReal ω.toEReal x s t)
    (hg : ConvexOn ℝ univ g) (hω : ConvexOn ℝ univ ω)
    (hdω : Differentiable ℝ ω) (k : ℕ) :
    -(t k • s k-fderiv ℝ ω (x k)+fderiv ℝ ω (x (k+1))) ∈
      subdifferentialAt (t k • g) (x (k+1)) := by
  let ell := mirror_c_problem_functional ω.toEReal (x k) (s k) (t k)
  let q : E → ℝ := fun u => ell u+ω u
  have hell : ell = t k • s k-fderiv ℝ ω (x k) := by simp [ell, mirror_c_problem_functional, Function.toEReal]
  have hlin : ConvexOn ℝ univ (fun u => ell u) := by
    refine ⟨convex_univ, ?_⟩
    intro u _ v _ a b ha hb hab
    simp only [map_add, map_smul, smul_eq_mul]
    exact le_rfl
  have hq : ConvexOn ℝ univ q := hlin.add hω
  have hqd : HasFDerivAt q (ell+fderiv ℝ ω (x (k+1))) (x (k+1)) :=
    ell.hasFDerivAt.add (hdω _).hasFDerivAt
  have hmin : IsMinOn (q+t k • g) univ (x (k+1)) := by
    intro z _
    have hh := h.isMinOn k (mem_univ z)
    change (((ell (x (k+1)) : ℝ) : EReal)+(t k : EReal)*(g (x (k+1)) : EReal))+
      (ω (x (k+1)) : EReal) ≤ ((ell z : EReal)+(t k : EReal)*(g z : EReal))+(ω z : EReal) at hh
    have hh' : ell (x (k+1))+t k*g (x (k+1))+ω (x (k+1)) ≤ ell z+t k*g z+ω z := by
      exact_mod_cast hh
    change ell (x (k+1))+ω (x (k+1))+t k*g (x (k+1)) ≤ ell z+ω z+t k*g z
    linarith
  have hz : (0 : StrongDual ℝ E) ∈ subdifferentialAt (q+t k • g) (x (k+1)) := by
    rw [← subdifferentialWithinAt_univ, zero_mem_subdifferentialWithinAt_iff]
    exact hmin
  have htg : ConvexOn ℝ univ (t k • g) := ConvexOn.smul (h.stepsize_pos k).le hg
  rw [subdifferentialAt_add_eq_of_continuousAt (f₁ := q) (f₂ := t k • g) hq htg hqd.continuousAt] at hz
  have hsingle : subdifferentialAt q (x (k+1)) = {ell+fderiv ℝ ω (x (k+1))} := by
    rw [← subdifferentialWithinAt_univ]
    exact subdifferentialWithinAt_eq_singleton (by simp) hq hqd
  rw [hsingle] at hz
  obtain ⟨p, hp, v, hv, he⟩ := Set.mem_add.mp hz
  obtain rfl := Set.mem_singleton_iff.mp hp
  have hv' : v = -(ell+fderiv ℝ ω (x (k+1))) := by
    rw [eq_neg_iff_add_eq_zero]
    simpa only [add_comm] using he
  simpa only [hv', hell] using hv

/-- Sufficient progress for a finite-valued composite mirror trajectory. A
Lipschitz objective and a strongly convex differentiable mirror map control the
error by the square of the actual step parameter. -/
theorem is_mirror_c_trajectory.step_potential_real
    {f g ω : E → ℝ} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f.toEReal g.toEReal ω.toEReal x s t)
    {G : NNReal} (hLip : LipschitzWith G f) (hg : ConvexOn ℝ univ g)
    {σ : ℝ} (hσ : 0 < σ) (hω : StrongConvexOn univ σ ω)
    (hdω : Differentiable ℝ ω) (z : E) (k : ℕ) :
    t k*((f (x (k+1))+g (x (k+1)))-(f z+g z)) ≤
      mirrorDivergence ω z (x k)-mirrorDivergence ω z (x (k+1))+
        (2*(G : ℝ)^2/σ)*(t k)^2 := by
  have hωc := (hω.strictConvexOn hσ).convexOn
  have hp := h.subgradient_update_real hg hωc hdω k
  rw [← subdifferentialWithinAt_univ, mem_subdifferentialWithinAt] at hp
  have hpg := hp z (mem_univ z)
  simp only [Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply] at hpg
  have hsf : s k ∈ subdifferentialAt f (x k) := h.subgradient_mem k
  have hsn := hLip.norm_le_of_mem_subdifferentialAt hsf
  rw [← subdifferentialWithinAt_univ, mem_subdifferentialWithinAt] at hsf
  have hpf := hsf z (mem_univ z)
  have hfnext := hLip.dist_le_mul (x (k+1)) (x k)
  rw [Real.dist_eq] at hfnext
  have hdiff : f (x (k+1))-f (x k) ≤ (G : ℝ)*‖x (k+1)-x k‖ :=
    (le_abs_self _).trans (by simpa only [dist_eq_norm] using hfnext)
  have hsn' : s k (x k-x (k+1)) ≤ (G : ℝ)*‖x (k+1)-x k‖ := by
    calc
      _ ≤ ‖s k (x k-x (k+1))‖ := le_abs_self _
      _ ≤ ‖s k‖*‖x k-x (k+1)‖ := (s k).le_opNorm _
      _ ≤ _ := by simpa only [norm_sub_rev] using mul_le_mul_of_nonneg_right hsn (norm_nonneg (x k-x (k+1)))
  have hmul := mul_le_mul_of_nonneg_left (add_le_add hdiff hsn') (h.stepsize_pos k).le
  have hpd := hω.firstOrder_of_hasFDerivAt (hdω (x k)).hasFDerivAt (mem_univ _) (mem_univ (x (k+1)))
  have hD : σ/2*‖x (k+1)-x k‖^2 ≤ mirrorDivergence ω (x (k+1)) (x k) := by
    dsimp [mirrorDivergence]
    linarith
  have htel : t k*((f (x (k+1))+g (x (k+1)))-(f z+g z)) ≤
      mirrorDivergence ω z (x k)-mirrorDivergence ω z (x (k+1))-
        mirrorDivergence ω (x (k+1)) (x k)+2*t k*(G : ℝ)*‖x (k+1)-x k‖ := by
    have hfe := mul_le_mul_of_nonneg_left hpf (h.stepsize_pos k).le
    have hs : s k (z-x k) = s k (z-x (k+1))-s k (x k-x (k+1)) := by
      rw [← map_sub]
      congr 1
      abel
    rw [hs] at hfe
    dsimp [mirrorDivergence]
    simp only [map_sub] at *
    nlinarith
  have hyoung : 2*t k*(G : ℝ)*‖x (k+1)-x k‖-σ/2*‖x (k+1)-x k‖^2 ≤
      (2*(G : ℝ)^2/σ)*(t k)^2 := by
    calc
      _ ≤ 2*(G : ℝ)^2*(t k)^2/σ := by
        apply (le_div_iff₀ hσ).mpr
        nlinarith [sq_nonneg (σ*‖x (k+1)-x k‖-2*t k*(G : ℝ))]
      _ = _ := by ring
  linarith

/-- Diminishing divergent steps make the best visited composite objective value
tend to the minimum for a finite-valued Mirror-C trajectory. Nonsmoothness of
both objective summands is allowed. No value or iterate convergence is assumed;
this theorem deliberately does not claim convergence of the last iterate. -/
theorem is_mirror_c_trajectory.best_value_tendsto_real
    {f g ω : E → ℝ} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f.toEReal g.toEReal ω.toEReal x s t)
    {G : NNReal} (hLip : LipschitzWith G f) (hg : ConvexOn ℝ univ g)
    {σ : ℝ} (hσ : 0 < σ) (hω : StrongConvexOn univ σ ω)
    (hdω : Differentiable ℝ ω) {z : E} (hz : IsMinOn (f+g) univ z)
    (ht0 : Tendsto t atTop (𝓝 0))
    (htsum : Tendsto (fun n => ∑ i ∈ range n, t i) atTop atTop) :
    Tendsto (fun k => sInf {v | ∃ i ∈ range (k+1),
      f (x (i+1))+g (x (i+1)) = v}) atTop (𝓝 (f z+g z)) := by
  let F := fun u => f u+g u
  let B := fun k => sInf {v | ∃ i ∈ range (k+1), F (x (i+1))=v}
  let V := fun n => mirrorDivergence ω z (x n)
  let S := fun n => ∑ i ∈ range n, t i
  let Q := fun n => ∑ i ∈ range n, (t i)^2
  let C := 2*(G : ℝ)^2/σ
  have hB_le (k i : ℕ) (hi : i < k+1) : B k ≤ F (x (i+1)) := by
    have hfin : {v | ∃ j ∈ range (k+1), F (x (j+1))=v}.Finite :=
      (finite_toSet (range (k+1))).image (fun j => F (x (j+1)))
    exact csInf_le hfin.bddBelow ⟨i, mem_range.mpr hi, rfl⟩
  have hB_ge (k : ℕ) : 0 ≤ B k-F z := by
    apply sub_nonneg.mpr
    apply le_csInf
    · exact ⟨F (x 1), 0, by simp, rfl⟩
    · rintro v ⟨i, hi, rfl⟩
      exact hz (mem_univ _)
  have hV (n : ℕ) : 0 ≤ V n := by
    have hs := hω.firstOrder_of_hasFDerivAt (hdω (x n)).hasFDerivAt (mem_univ _) (mem_univ z)
    dsimp [V, mirrorDivergence]
    nlinarith [mul_nonneg (show 0 ≤ σ/2 by positivity) (sq_nonneg ‖z-x n‖)]
  have hfinite (k : ℕ) : S (k+1)*(B k-F z) ≤ V 0+C*Q (k+1) := by
    have hs : S (k+1)*(B k-F z) ≤ V 0-V (k+1)+C*Q (k+1) := by
      calc
        _ = ∑ i ∈ range (k+1), t i*(B k-F z) := by simp only [S, sum_mul]
        _ ≤ ∑ i ∈ range (k+1), (V i-V (i+1)+C*(t i)^2) := by
          apply sum_le_sum
          intro i hi
          have hm := mul_le_mul_of_nonneg_left
            (sub_le_sub_right (hB_le k i (mem_range.mp hi)) (F z)) (h.stepsize_pos i).le
          exact hm.trans (h.step_potential_real hLip hg hσ hω hdω z i)
        _ = _ := by rw [sum_add_distrib, sum_range_sub', ← mul_sum]
    linarith [hV (k+1)]
  have hsmall : (fun i => (t i)^2) =o[atTop] t := by
    simpa only [pow_two, one_mul] using
      ((Asymptotics.isLittleO_one_iff ℝ).mpr ht0).mul_isBigO (Asymptotics.isBigO_refl t atTop)
  have hratio := ((hsmall.sum_range (fun i => (h.stepsize_pos i).le) htsum).tendsto_div_nhds_zero).comp
    (tendsto_add_atTop_nat 1)
  have hS : Tendsto (fun k => S (k+1)) atTop atTop := htsum.comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun k => V 0/S (k+1)+C*(Q (k+1)/S (k+1))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using!
      (hS.const_div_atTop (V 0)).add (hratio.const_mul C)
  have hgap : Tendsto (fun k => B k-F z) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall hB_ge) ?_ hlim
    filter_upwards [hS.eventually_gt_atTop 0] with k hk
    calc
      _ ≤ (V 0+C*Q (k+1))/S (k+1) := by
        apply (le_div_iff₀ hk).mpr
        nlinarith [hfinite k]
      _ = _ := by ring
  simpa only [B, F, sub_add_cancel, zero_add] using hgap.add_const (F z)

/-- The predefined square-root schedule tends to zero but has divergent total
weight. These facts are proved from its formula, so the algorithmic corollary
does not ask the user to supply step-parameter limit hypotheses. -/
theorem mirror_descent_predefined_diminishing_stepsize_limits
    {Lf σ : ℝ} (hLf : 0 < Lf) (hσ : 0 < σ) :
    Tendsto (mirror_descent_predefined_diminishing_stepsize Lf σ) atTop (𝓝 0) ∧
      Tendsto (fun n => ∑ i ∈ range n,
        mirror_descent_predefined_diminishing_stepsize Lf σ i) atTop atTop := by
  let c := Real.sqrt (2*σ)/Lf
  have hc : 0 < c := by dsimp [c]; positivity
  have he (n : ℕ) : mirror_descent_predefined_diminishing_stepsize Lf σ n =
      c/Real.sqrt ((n : ℝ)+1) := by
    simp only [mirror_descent_predefined_diminishing_stepsize_apply, c]
    ring
  have hn : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp
        (tendsto_add_atTop_nat 1)
  constructor
  · convert (Real.tendsto_sqrt_atTop.comp hn).const_div_atTop c using 1
    funext n
    exact he n
  · apply tendsto_atTop_mono ?_ (Tendsto.const_mul_atTop hc
      Real.tendsto_sum_range_one_div_nat_succ_atTop)
    intro n
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hsq : Real.sqrt ((i : ℝ)+1) ≤ (i : ℝ)+1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) i]⟩
    rw [he]
    simpa only [div_eq_mul_inv, one_mul] using
      div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.mpr (by positivity)) hsq

/-- The Mirror-C trajectory with the existing predefined schedule has best
objective values converging to the minimum, for finite-valued summands and a
strongly convex differentiable mirror potential. -/
theorem is_mirror_c_trajectory.predefined_best_value_tendsto_real
    {f g ω : E → ℝ} {x : ℕ → E} {s : ℕ → StrongDual ℝ E}
    {G : NNReal} {σ : ℝ}
    (h : is_mirror_c_trajectory f.toEReal g.toEReal ω.toEReal x s
      (mirror_descent_predefined_diminishing_stepsize G σ))
    (hG : 0 < (G : ℝ)) (hLip : LipschitzWith G f) (hg : ConvexOn ℝ univ g)
    (hσ : 0 < σ) (hω : StrongConvexOn univ σ ω) (hdω : Differentiable ℝ ω)
    {z : E} (hz : IsMinOn (f+g) univ z) :
    Tendsto (fun k => sInf {v | ∃ i ∈ range (k+1),
      f (x (i+1))+g (x (i+1)) = v}) atTop (𝓝 (f z+g z)) := by
  obtain ⟨ht0, hsum⟩ := mirror_descent_predefined_diminishing_stepsize_limits hG hσ
  exact h.best_value_tendsto_real hLip hg hσ hω hdω hz ht0 hsum

namespace ReasLib.Optimization.Algorithms.MirrorDescent

open InnerProductSpace (toDualMap)
open ReasLib.Analysis.SpecialFunctions.HarmonicTail

variable [CompleteSpace E]
variable {f ω : E → EReal} {C XStar : Set E} {fOpt σ : ℝ}
variable {x g : ℕ → E} {t : ℕ → ℝ}

omit [CompleteSpace E] in
/-- At an effective-domain point, the Riesz image of a Euclidean subgradient of the real part
of a proper extended-real objective is an algebraic subgradient of the original objective. -/
private lemma selected_subgradient_toDualMap_mem
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    {y v : E} (hy : y ∈ effective_domain f)
    (hv : v ∈ euclideanSubdifferentialAt (fun z ↦ (f z).toReal) y) :
    (toDualMap ℝ E v : Module.Dual ℝ E) ∈ subdifferential f y := by
  exact mem_subdifferential_of_mem_subdifferential_toReal_of_isProper
    h_problem.toIsProperExtendedRealFunction hy
    (mem_strongDualSubdifferential.mp (mem_euclideanSubdifferentialAt_iff.mp hv))

/-- Every selected Euclidean subgradient of a constrained mirror-descent trajectory has norm
at most the uniform bound on subgradients of the objective over the feasible set. -/
lemma selected_subgradient_norm_le
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (h_bound : SubgradientNormBoundOn f C)
    (h_traj :
      is_mirror_descent_trajectory (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    (n : ℕ) :
    ‖g n‖ ≤ h_bound.L_f := by
  -- Convert the Euclidean selected subgradient into the owner strong-dual subgradient surface.
  have hx_feasible : x n ∈ C := h_traj.mem_feasible_set n
  have hx_dom : x n ∈ effective_domain f := by
    exact interior_subset (h_problem.feasible_subset_interior_effective_domain hx_feasible)
  have hstrong :
      (toDualMap ℝ E (g n) : Module.Dual ℝ E) ∈ subdifferential f (x n) :=
    selected_subgradient_toDualMap_mem
      (h_problem := h_problem) hx_dom (h_traj.subgradient_mem n)
  simpa [mem_strongDualSubdifferential] using h_bound.norm_le hx_feasible hstrong

/-- For a constrained mirror-descent trajectory, the sum of stepsize-weighted objective gaps
through iteration `N` is bounded by the initial Bregman distance to an optimizer plus
the accumulated correction `(1 / (2σ)) ∑_{n=0}^N t_n^2 ‖g_n‖^2`. The potential’s real part
is differentiable on its subdifferential domain. -/
lemma weighted_gap_sum_le
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (hω : IsBregmanPotentialOn ω C σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_traj :
      is_mirror_descent_trajectory (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    {xStar : E} (hxStar : xStar ∈ XStar)
    (N : ℕ) :
    Finset.sum (Finset.range (N + 1)) (fun n ↦ t n * ((f (x n)).toReal - fOpt)) ≤
      B[ω] xStar (x 0) +
        (1 / (2 * σ)) *
          Finset.sum (Finset.range (N + 1))
            (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) := by
  have hpointwise :
      ∀ n ∈ Finset.range (N + 1),
        t n * ((f (x n)).toReal - fOpt) ≤
          B[ω] xStar (x n) - B[ω] xStar (x (n + 1)) +
            ((t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) / (2 * σ) := by
    intro n hn
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      mirror_descent_fundamental_inequality
        (h_problem := h_problem) (hω := hω) (hω_diff := hω_diff)
        (h_traj := h_traj) hxStar n
  have hsum_le := Finset.sum_le_sum hpointwise
  have hsplit :
      Finset.sum (Finset.range (N + 1))
        (fun n ↦
          (B[ω] xStar (x n) - B[ω] xStar (x (n + 1))) +
            ((t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) / (2 * σ)) =
        Finset.sum (Finset.range (N + 1))
            (fun n ↦ B[ω] xStar (x n) - B[ω] xStar (x (n + 1))) +
          Finset.sum (Finset.range (N + 1))
            (fun n ↦ ((t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) / (2 * σ)) := by
    rw [Finset.sum_add_distrib]
  calc
    Finset.sum (Finset.range (N + 1)) (fun n ↦ t n * ((f (x n)).toReal - fOpt))
      ≤ Finset.sum (Finset.range (N + 1))
          (fun n ↦
            (B[ω] xStar (x n) - B[ω] xStar (x (n + 1))) +
              ((t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) / (2 * σ)) := hsum_le
    _ =
        Finset.sum (Finset.range (N + 1))
            (fun n ↦ B[ω] xStar (x n) - B[ω] xStar (x (n + 1))) +
          Finset.sum (Finset.range (N + 1))
            (fun n ↦ ((t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) / (2 * σ)) := hsplit
    _ = (B[ω] xStar (x 0) - B[ω] xStar (x (N + 1))) +
          Finset.sum (Finset.range (N + 1))
            (fun n ↦ ((t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) / (2 * σ)) := by
          rw [Finset.sum_range_sub' (fun n ↦ B[ω] xStar (x n)) (N + 1)]
    _ ≤ B[ω] xStar (x 0) +
          Finset.sum (Finset.range (N + 1))
            (fun n ↦ ((t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) / (2 * σ)) := by
          have hxStar_data : xStar ∈ C ∧ IsMinOn f C xStar := by
            simpa [h_problem.optimal_set_eq] using hxStar
          have htail_nonneg :
              0 ≤ B[ω] xStar (x (N + 1)) := by
            exact (show 0 ≤ (σ / 2) * ‖xStar - x (N + 1)‖ ^ 2 from
              mul_nonneg (div_nonneg hω.sigma_pos.le (by norm_num)) (sq_nonneg _)).trans
              (bregmanDistance_lower_quadratic_bound_of_strongConvexOn hω.strongConvexOn
                hxStar_data.1 (h_traj.mem_feasible_set (N + 1))
                (hω_diff _ (mirrorDescent_memSubdifferentialDomain hω h_traj (N + 1))))
          linarith
    _ = B[ω] xStar (x 0) +
          (1 / (2 * σ)) *
            Finset.sum (Finset.range (N + 1))
              (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) := by
          simp [div_eq_mul_inv, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

/-- For a constrained mirror-descent trajectory with a potential whose real part is
differentiable on its subdifferential domain, the running-best gap is bounded by the initial
Bregman distance to an optimizer plus the correction using the selected subgradient norms,
divided by the positive stepsize prefix sum. -/
lemma best_gap_le_with_norm_correction
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (hω : IsBregmanPotentialOn ω C σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_traj :
      is_mirror_descent_trajectory (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    {xStar : E} (hxStar : xStar ∈ XStar)
    (N : ℕ) :
    best_achieved_function_value (fun y ↦ (f y).toReal) x N - fOpt ≤
      (B[ω] xStar (x 0) +
          (1 / (2 * σ)) *
            Finset.sum (Finset.range (N + 1))
              (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ))) /
        Finset.sum (Finset.range (N + 1)) (fun n ↦ t n) := by
  let S : ℕ → ℝ := fun j ↦ Finset.sum (Finset.range (j + 1)) (fun n ↦ t n)
  let bestGap : ℕ → ℝ :=
    fun j ↦ best_achieved_function_value (fun y ↦ (f y).toReal) x j - fOpt
  have h_stepsize_nonneg : ∀ n, 0 ≤ t n := fun n ↦ le_of_lt (h_traj.stepsize_pos n)
  have hS_pos : 0 < S N :=
    positive_stepsize_prefix_sum_pos t h_traj.stepsize_pos N
  have hS_best :
      Finset.sum (Finset.range (N + 1)) (fun n ↦ t n * bestGap N) = S N * bestGap N := by
    symm
    dsimp [S]
    exact Finset.sum_mul (Finset.range (N + 1)) (fun n ↦ t n) (bestGap N)
  have hbest_sum_le :
      S N * bestGap N ≤
        Finset.sum (Finset.range (N + 1)) (fun n ↦ t n * ((f (x n)).toReal - fOpt)) := by
    -- Compare the running-best gap against each prefix term and then sum the inequalities.
    rw [← hS_best]
    refine Finset.sum_le_sum ?_
    intro n hn
    have hbest_le :
        best_achieved_function_value (fun y ↦ (f y).toReal) x N ≤ (f (x n)).toReal :=
      best_achieved_function_value_le_objective_value
        (fun y ↦ (f y).toReal) x N n hn
    exact
      mul_le_mul_of_nonneg_left
        (sub_le_sub_right hbest_le fOpt)
        (h_stepsize_nonneg n)
  have hweighted :=
    weighted_gap_sum_le
      (h_problem := h_problem) (hω := hω) (hω_diff := hω_diff)
      (h_traj := h_traj) hxStar N
  have hmain :
      S N * bestGap N ≤
        B[ω] xStar (x 0) +
          (1 / (2 * σ)) *
            Finset.sum (Finset.range (N + 1))
              (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) := by
    exact hbest_sum_le.trans hweighted
  have hdiv :
      bestGap N ≤
        (B[ω] xStar (x 0) +
            (1 / (2 * σ)) *
              Finset.sum (Finset.range (N + 1))
                (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ))) / S N := by
    -- Divide by the strictly positive stepsize prefix sum to isolate the best-gap term.
    rw [le_div_iff₀ hS_pos]
    simpa [S, bestGap, mul_comm, mul_left_comm, mul_assoc] using hmain
  exact by
    simpa [S, bestGap] using hdiv

/-- For a constrained mirror-descent trajectory with a potential whose real part is
differentiable on its subdifferential domain, a uniform subgradient norm bound `L_f` gives
a running-best gap estimate. Its numerator is the initial Bregman distance to an optimizer
plus `(L_f² / (2σ)) ∑_{n=0}^N t_n²`, and its denominator is the stepsize prefix sum. -/
lemma best_gap_le
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (hω : IsBregmanPotentialOn ω C σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_bound : SubgradientNormBoundOn f C)
    (h_traj :
      is_mirror_descent_trajectory (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    {xStar : E} (hxStar : xStar ∈ XStar)
    (N : ℕ) :
    best_achieved_function_value (fun y ↦ (f y).toReal) x N - fOpt ≤
      (B[ω] xStar (x 0) +
          (h_bound.L_f ^ (2 : ℕ) / (2 * σ)) *
            Finset.sum (Finset.range (N + 1)) (fun n ↦ (t n) ^ (2 : ℕ))) /
        Finset.sum (Finset.range (N + 1)) (fun n ↦ t n) := by
  -- Start from the exact correction term and dominate each `‖g n‖²` by `h_bound.L_f²`.
  have hbase :=
    best_gap_le_with_norm_correction
      (h_problem := h_problem) (hω := hω) (hω_diff := hω_diff)
      (h_traj := h_traj) hxStar N
  have hcorr_le :
      (1 / (2 * σ)) *
          Finset.sum (Finset.range (N + 1))
            (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) ≤
        (h_bound.L_f ^ (2 : ℕ) / (2 * σ)) *
          Finset.sum (Finset.range (N + 1)) (fun n ↦ (t n) ^ (2 : ℕ)) := by
    -- Replace each norm square by the uniform bound `h_bound.L_f²`.
    have hsum_le :
        Finset.sum (Finset.range (N + 1))
            (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) ≤
          Finset.sum (Finset.range (N + 1))
            (fun n ↦ (t n) ^ (2 : ℕ) * h_bound.L_f ^ (2 : ℕ)) := by
      refine Finset.sum_le_sum ?_
      intro n hn
      have hnorm_le :=
        selected_subgradient_norm_le
          (f := f) (ω := ω) (C := C) (XStar := XStar) (fOpt := fOpt)
          (x := x) (g := g) (t := t) h_problem h_bound h_traj n
      have hsq_le : ‖g n‖ ^ (2 : ℕ) ≤ h_bound.L_f ^ (2 : ℕ) := by
        have hnorm_nonneg : 0 ≤ ‖g n‖ := norm_nonneg _
        have hLf_nonneg : 0 ≤ h_bound.L_f := le_of_lt h_bound.L_f_pos
        nlinarith
      exact mul_le_mul_of_nonneg_left hsq_le (sq_nonneg (t n))
    have hcoeff_nonneg : 0 ≤ 1 / (2 * σ) := by
      have htwoσ_pos : 0 < 2 * σ := by
        nlinarith [hω.sigma_pos]
      exact le_of_lt (one_div_pos.mpr htwoσ_pos)
    have hsum_factor :
        Finset.sum (Finset.range (N + 1))
            (fun n ↦ (t n) ^ (2 : ℕ) * h_bound.L_f ^ (2 : ℕ)) =
          Finset.sum (Finset.range (N + 1)) (fun n ↦ (t n) ^ (2 : ℕ)) *
            h_bound.L_f ^ (2 : ℕ) := by
      exact
        (Finset.sum_mul (Finset.range (N + 1)) (fun n ↦ (t n) ^ (2 : ℕ))
          (h_bound.L_f ^ (2 : ℕ))).symm
    calc
      (1 / (2 * σ)) *
          Finset.sum (Finset.range (N + 1))
            (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ))
        ≤ (1 / (2 * σ)) *
            Finset.sum (Finset.range (N + 1))
              (fun n ↦ (t n) ^ (2 : ℕ) * h_bound.L_f ^ (2 : ℕ)) := by
                exact mul_le_mul_of_nonneg_left hsum_le hcoeff_nonneg
      _ = (1 / (2 * σ)) *
            (Finset.sum (Finset.range (N + 1)) (fun n ↦ (t n) ^ (2 : ℕ)) *
              h_bound.L_f ^ (2 : ℕ)) := by
            rw [hsum_factor]
      _ = (h_bound.L_f ^ (2 : ℕ) / (2 * σ)) *
            Finset.sum (Finset.range (N + 1)) (fun n ↦ (t n) ^ (2 : ℕ)) := by
            ring
  have hprefix_pos :
      0 < Finset.sum (Finset.range (N + 1)) (fun n ↦ t n) :=
    positive_stepsize_prefix_sum_pos t h_traj.stepsize_pos N
  -- Monotonicity in the numerator transfers the exact estimate to the uniform bound.
  calc
    best_achieved_function_value (fun y ↦ (f y).toReal) x N - fOpt
      ≤ (B[ω] xStar (x 0) +
            (1 / (2 * σ)) *
              Finset.sum (Finset.range (N + 1))
                (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ))) /
          Finset.sum (Finset.range (N + 1)) (fun n ↦ t n) := hbase
    _ ≤ (B[ω] xStar (x 0) +
            (h_bound.L_f ^ (2 : ℕ) / (2 * σ)) *
              Finset.sum (Finset.range (N + 1)) (fun n ↦ (t n) ^ (2 : ℕ))) /
          Finset.sum (Finset.range (N + 1)) (fun n ↦ t n) := by
            exact
              div_le_div_of_nonneg_right
                (by
                  simpa [add_comm, add_left_comm, add_assoc] using
                    add_le_add_right hcorr_le (B[ω] xStar (x 0)))
                (le_of_lt hprefix_pos)

omit [CompleteSpace E] in
/-- For the adaptive mirror-descent schedule with fallback norm bound `L_f` and positive
Bregman modulus `σ`, the accumulated correction `(1 / (2σ)) ∑_{n=0}^k t_n² ‖g_n‖²`
is bounded by the harmonic prefix sum through iteration `k`. The correction vanishes at
indices where the selected subgradient is zero. -/
lemma adaptive_correction_le_harmonic_prefix
    (hω : IsBregmanPotentialOn ω C σ)
    (h_bound : SubgradientNormBoundOn f C)
    (h_stepsize : t = mirror_descent_adaptive_stepsize h_bound.L_f σ g)
    (k : ℕ) :
    (1 / (2 * σ)) *
        Finset.sum (Finset.range (k + 1))
          (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) ≤
      harmonicPrefixSum k := by
  -- Normalize each adaptive summand to `1 / (n + 1)` by splitting on whether `g n = 0`.
  have hpointwise :
      ∀ n ∈ Finset.range (k + 1),
        (1 / (2 * σ)) * ((t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) ≤ 1 / ((n : ℝ) + 1) := by
    intro n hn
    by_cases hg0 : g n = 0
    · -- In the zero branch the weighted correction vanishes.
      rw [h_stepsize, mirror_descent_adaptive_stepsize_apply_zero _ _ _ hg0]
      simp only [hg0, norm_zero, sq, mul_zero]
      positivity
    · -- In the nonzero branch the adaptive formula makes the weighted term exactly `1 / (n + 1)`.
      have hσ_ne : σ ≠ 0 := ne_of_gt hω.sigma_pos
      have hnorm_ne : ‖g n‖ ≠ 0 := by
        simpa [norm_eq_zero] using hg0
      have hsqrt_ne : Real.sqrt ((n : ℝ) + 1) ≠ 0 := by positivity
      have hσ_nonneg : 0 ≤ 2 * σ := by nlinarith [hω.sigma_pos]
      have hn_nonneg : 0 ≤ (n : ℝ) + 1 := by positivity
      rw [h_stepsize, mirror_descent_adaptive_stepsize_apply_nonzero _ _ _ hg0]
      calc
        (1 / (2 * σ)) *
            ((Real.sqrt (2 * σ) / (‖g n‖ * Real.sqrt ((n : ℝ) + 1))) ^ (2 : ℕ) *
              ‖g n‖ ^ (2 : ℕ))
          = ‖g n‖ ^ (2 : ℕ) / (‖g n‖ ^ (2 : ℕ) * ((n : ℝ) + 1)) := by
              field_simp [hσ_ne, hnorm_ne, hsqrt_ne]
              nlinarith [Real.sq_sqrt hσ_nonneg, Real.sq_sqrt hn_nonneg]
        _ ≤ 1 / ((n : ℝ) + 1) := by
              field_simp [pow_two, hnorm_ne]
              norm_num
  calc
    (1 / (2 * σ)) *
        Finset.sum (Finset.range (k + 1))
          (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ))
      = Finset.sum (Finset.range (k + 1))
          (fun n ↦ (1 / (2 * σ)) * ((t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ))) := by
            rw [Finset.mul_sum]
    _ ≤ Finset.sum (Finset.range (k + 1)) (fun n ↦ 1 / ((n : ℝ) + 1)) := by
          exact Finset.sum_le_sum hpointwise
    _ = harmonicPrefixSum k := by
          rw [← harmonicPrefixSum_eq_sum]

/-- The adaptive stepsize prefix sum dominates the inverse-square-root prefix sum scaled
by `√(2σ) / L_f` when each selected subgradient has norm at most `L_f`. -/
private lemma adaptive_prefix_lower_bound
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (h_bound : SubgradientNormBoundOn f C)
    (h_traj :
      is_mirror_descent_trajectory (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    (h_stepsize : t = mirror_descent_adaptive_stepsize h_bound.L_f σ g)
    (k : ℕ) :
    (Real.sqrt (2 * σ) / h_bound.L_f) * inverseSqrtPrefixSum k ≤
      Finset.sum (Finset.range (k + 1)) (fun n ↦ t n) := by
  -- Compare each adaptive stepsize with the fallback `√(2σ) / (L_f √(n + 1))`.
  have hpointwise :
      ∀ n ∈ Finset.range (k + 1),
        (Real.sqrt (2 * σ) / h_bound.L_f) * (1 / Real.sqrt ((n : ℝ) + 1)) ≤ t n := by
    intro n hn
    by_cases hg0 : g n = 0
    · -- The zero branch is exactly the fallback formula.
      rw [h_stepsize, mirror_descent_adaptive_stepsize_apply_zero _ _ _ hg0]
      simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    · -- The nonzero branch improves the denominator because `‖g n‖ ≤ L_f`.
      have hnorm_le :=
        selected_subgradient_norm_le
          (f := f) (ω := ω) (C := C) (XStar := XStar) (fOpt := fOpt)
          (x := x) (g := g) (t := t) h_problem h_bound h_traj n
      have hcoeff_nonneg : 0 ≤ Real.sqrt (2 * σ) := by positivity
      have hnorm_pos : 0 < ‖g n‖ := by
        simpa [norm_eq_zero] using hg0
      have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := by positivity
      rw [h_stepsize, mirror_descent_adaptive_stepsize_apply_nonzero _ _ _ hg0]
      calc
        (Real.sqrt (2 * σ) / h_bound.L_f) * (1 / Real.sqrt ((n : ℝ) + 1))
          = Real.sqrt (2 * σ) / (h_bound.L_f * Real.sqrt ((n : ℝ) + 1)) := by
              field_simp [ne_of_gt h_bound.L_f_pos, ne_of_gt hsqrt_pos]
        _ ≤ Real.sqrt (2 * σ) / (‖g n‖ * Real.sqrt ((n : ℝ) + 1)) := by
              have hden_le :
                  ‖g n‖ * Real.sqrt ((n : ℝ) + 1) ≤
                    h_bound.L_f * Real.sqrt ((n : ℝ) + 1) := by
                exact mul_le_mul_of_nonneg_right hnorm_le (by positivity)
              exact div_le_div_of_nonneg_left hcoeff_nonneg (mul_pos hnorm_pos hsqrt_pos) hden_le
  calc
    (Real.sqrt (2 * σ) / h_bound.L_f) * inverseSqrtPrefixSum k
      = Finset.sum (Finset.range (k + 1))
          (fun n ↦ (Real.sqrt (2 * σ) / h_bound.L_f) * (1 / Real.sqrt ((n : ℝ) + 1))) := by
            rw [inverseSqrtPrefixSum_eq_sum, Finset.mul_sum]
    _ ≤ Finset.sum (Finset.range (k + 1)) (fun n ↦ t n) := by
          exact Finset.sum_le_sum hpointwise

/-- For a constrained mirror-descent trajectory with uniformly bounded subgradients and a
potential whose real part is differentiable on its subdifferential domain, the running-best
objective values converge to the optimum if the ratio of the squared-stepsize prefix sum
to the stepsize prefix sum tends to zero. -/
theorem best_value_tendsto_of_stepsize_ratio
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (hω : IsBregmanPotentialOn ω C σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_bound : SubgradientNormBoundOn f C)
    (h_traj :
      is_mirror_descent_trajectory (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    (h_ratio :
      Filter.Tendsto
        (fun k ↦
          (Finset.sum (Finset.range (k + 1)) fun n ↦ (t n) ^ (2 : ℕ)) /
            (Finset.sum (Finset.range (k + 1)) fun n ↦ t n))
        Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun k ↦ best_achieved_function_value (fun y ↦ (f y).toReal) x k)
      Filter.atTop (nhds fOpt) := by
  rcases h_problem.optimal_set_nonempty with ⟨xStar, hxStar⟩
  let S : ℕ → ℝ := fun k ↦ Finset.sum (Finset.range (k + 1)) (fun n ↦ t n)
  let Q : ℕ → ℝ := fun k ↦ Finset.sum (Finset.range (k + 1)) (fun n ↦ (t n) ^ (2 : ℕ))
  let bestGap : ℕ → ℝ :=
    fun k ↦ best_achieved_function_value (fun y ↦ (f y).toReal) x k - fOpt
  have hS_atTop :
      Filter.Tendsto S Filter.atTop Filter.atTop :=
    projected_stepsize_prefix_sum_tendsto_atTop_of_ratio_tendsto_zero
      (t := t) h_traj.stepsize_pos h_ratio
  have hbest_nonneg : ∀ k, 0 ≤ bestGap k := by
    intro k
    obtain ⟨j, hj⟩ :=
      best_achieved_function_value_exists_eq (fun y ↦ (f y).toReal) x k
    change 0 ≤ best_achieved_function_value (fun y ↦ (f y).toReal) x k - fOpt
    rw [← hj]
    exact h_problem.objective_gap_nonneg (h_traj.mem_feasible_set j)
  have hfirst_tendsto :
      Filter.Tendsto
        (fun k ↦ (B[ω] xStar (x 0)) / S k)
        Filter.atTop (nhds 0) :=
    hS_atTop.const_div_atTop (B[ω] xStar (x 0))
  have hsecond_tendsto :
      Filter.Tendsto
        (fun k ↦ (h_bound.L_f ^ (2 : ℕ) / (2 * σ)) * (Q k / S k))
        Filter.atTop (nhds 0) := by
    have hratio' : Filter.Tendsto (fun k ↦ Q k / S k) Filter.atTop (nhds 0) := by
      simpa [Q, S] using h_ratio
    simpa using hratio'.const_mul (h_bound.L_f ^ (2 : ℕ) / (2 * σ))
  have hupper_tendsto :
      Filter.Tendsto
        (fun k ↦
          (B[ω] xStar (x 0)) / S k +
            (h_bound.L_f ^ (2 : ℕ) / (2 * σ)) * (Q k / S k))
        Filter.atTop (nhds 0) := by
    simpa using hfirst_tendsto.add hsecond_tendsto
  have hupper_bound :
      ∀ k,
        bestGap k ≤
          (B[ω] xStar (x 0)) / S k +
            (h_bound.L_f ^ (2 : ℕ) / (2 * σ)) * (Q k / S k) := by
    intro k
    have hbase :=
      best_gap_le
        (h_problem := h_problem) (hω := hω) (hω_diff := hω_diff) (h_bound := h_bound)
        (h_traj := h_traj) hxStar k
    have hS_pos_k : 0 < S k :=
      positive_stepsize_prefix_sum_pos t h_traj.stepsize_pos k
    calc
      bestGap k
        ≤ (B[ω] xStar (x 0) +
              (h_bound.L_f ^ (2 : ℕ) / (2 * σ)) *
                Finset.sum (Finset.range (k + 1)) (fun n ↦ (t n) ^ (2 : ℕ))) / S k := by
              simpa [bestGap, S, Q] using hbase
      _ = (B[ω] xStar (x 0)) / S k +
            (h_bound.L_f ^ (2 : ℕ) / (2 * σ)) * (Q k / S k) := by
            simp [Q]
            field_simp [S, ne_of_gt hS_pos_k]
  have hgap_tendsto_zero :
      Filter.Tendsto (fun k ↦ bestGap k) Filter.atTop (nhds 0) := by
    refine squeeze_zero hbest_nonneg hupper_bound hupper_tendsto
  simpa [bestGap, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    hgap_tendsto_zero.const_add fOpt

/-- For constrained mirror descent with uniformly bounded subgradients and a potential whose
real part is differentiable on its subdifferential domain, the predefined stepsizes
`√(2σ) / (L_f √(k + 1))` give the explicit logarithmic-over-square-root bound on the
running-best gap, in terms of the initial Bregman distance to any optimizer and for `k ≥ 1`. -/
theorem best_gap_le_predefined
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (hω : IsBregmanPotentialOn ω C σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_bound : SubgradientNormBoundOn f C)
    (h_traj :
      is_mirror_descent_trajectory (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    {xStar : E} (hxStar : xStar ∈ XStar)
    {k : ℕ} (hk : 1 ≤ k)
    (h_stepsize : t = mirror_descent_predefined_diminishing_stepsize h_bound.L_f σ) :
    best_achieved_function_value (fun y ↦ (f y).toReal) x k - fOpt ≤
      (h_bound.L_f / Real.sqrt (2 * σ)) *
        (B[ω] xStar (x 0) + 1 + Real.log ((k : ℝ) + 1)) /
        Real.sqrt ((k : ℝ) + 1) := by
  let D := B[ω] xStar (x 0)
  have hxStar_data : xStar ∈ C ∧ IsMinOn f C xStar := by
    simpa [h_problem.optimal_set_eq] using hxStar
  have hD_nonneg : 0 ≤ D := by
    exact (show 0 ≤ (σ / 2) * ‖xStar - x (0)‖ ^ 2 from
      mul_nonneg (div_nonneg hω.sigma_pos.le (by norm_num)) (sq_nonneg _)).trans
      (bregmanDistance_lower_quadratic_bound_of_strongConvexOn hω.strongConvexOn
        hxStar_data.1 (h_traj.mem_feasible_set (0))
        (hω_diff _ (mirrorDescent_memSubdifferentialDomain hω h_traj (0))))
  have hbase :=
    best_gap_le
      (h_problem := h_problem) (hω := hω) (hω_diff := hω_diff) (h_bound := h_bound)
      (h_traj := h_traj) hxStar k
  have hsum_eq :
      Finset.sum (Finset.range (k + 1)) (fun n ↦ t n) =
        (Real.sqrt (2 * σ) / h_bound.L_f) * inverseSqrtPrefixSum k :=
    _root_.MirrorDescent.sum_predefined h_stepsize k
  have hcorr :
      (h_bound.L_f ^ (2 : ℕ) / (2 * σ)) *
          Finset.sum (Finset.range (k + 1)) (fun n ↦ (t n) ^ (2 : ℕ)) =
        harmonicPrefixSum k := by
    -- The closed-form diminishing schedule makes each corrected summand equal `1 / (n + 1)`.
    rw [h_stepsize, harmonicPrefixSum_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hLf_ne : h_bound.L_f ≠ 0 := ne_of_gt h_bound.L_f_pos
    have hσ_ne : σ ≠ 0 := ne_of_gt hω.sigma_pos
    have hsqrt_ne : Real.sqrt ((n : ℝ) + 1) ≠ 0 := by positivity
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2σ_nonneg : 0 ≤ 2 * σ := by nlinarith [hω.sigma_pos]
    have hn1_nonneg : 0 ≤ (n : ℝ) + 1 := by positivity
    have hsqrt2σ_sq : Real.sqrt (2 * σ) ^ (2 : ℕ) = 2 * σ := Real.sq_sqrt h2σ_nonneg
    have hsqrtn_sq : Real.sqrt ((n : ℝ) + 1) ^ (2 : ℕ) = (n : ℝ) + 1 :=
      Real.sq_sqrt hn1_nonneg
    rw [mirror_descent_predefined_diminishing_stepsize_apply]
    calc
      (h_bound.L_f ^ (2 : ℕ) / (2 * σ)) *
          (Real.sqrt (2 * σ) / (h_bound.L_f * Real.sqrt ((n : ℝ) + 1))) ^ (2 : ℕ)
        = h_bound.L_f ^ (2 : ℕ) / (h_bound.L_f ^ (2 : ℕ) * ((n : ℝ) + 1)) := by
            field_simp [pow_two, hLf_ne, hσ_ne, hsqrt_ne]
            rw [hsqrt2σ_sq, hsqrtn_sq]
      _ = 1 / ((n : ℝ) + 1) := by
            field_simp [pow_two, hLf_ne, hn1_ne]
  have hInv_nonneg : 0 ≤ inverseSqrtPrefixSum k := by
    rw [inverseSqrtPrefixSum_eq_sum]
    exact Finset.sum_nonneg fun n hn ↦ by positivity
  have hnum_le :
      D +
          (h_bound.L_f ^ (2 : ℕ) / (2 * σ)) *
            Finset.sum (Finset.range (k + 1)) (fun n ↦ (t n) ^ (2 : ℕ)) ≤
        D + harmonicPrefixSum k := by
    rw [hcorr]
  have hratio :
      (D +
            (h_bound.L_f ^ (2 : ℕ) / (2 * σ)) *
              Finset.sum (Finset.range (k + 1)) (fun n ↦ (t n) ^ (2 : ℕ))) /
          Finset.sum (Finset.range (k + 1)) (fun n ↦ t n) ≤
        (h_bound.L_f / Real.sqrt (2 * σ)) *
          ((D + harmonicPrefixSum k) / inverseSqrtPrefixSum k) := by
    rw [hsum_eq]
    have hcoeff_nonneg' : 0 ≤ Real.sqrt (2 * σ) / h_bound.L_f := by
      exact div_nonneg (by positivity) (le_of_lt h_bound.L_f_pos)
    have hden_nonneg :
        0 ≤ (Real.sqrt (2 * σ) / h_bound.L_f) * inverseSqrtPrefixSum k := by
      exact mul_nonneg hcoeff_nonneg' hInv_nonneg
    have hdiv := div_le_div_of_nonneg_right hnum_le hden_nonneg
    have hLf_ne : h_bound.L_f ≠ 0 := ne_of_gt h_bound.L_f_pos
    have htwoσ_pos : 0 < 2 * σ := by
      nlinarith [hω.sigma_pos]
    have hsqrt_pos : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr htwoσ_pos
    have hsqrt_ne : Real.sqrt (2 * σ) ≠ 0 := ne_of_gt hsqrt_pos
    calc
      (D +
            (h_bound.L_f ^ (2 : ℕ) / (2 * σ)) *
              Finset.sum (Finset.range (k + 1)) (fun n ↦ (t n) ^ (2 : ℕ))) /
          ((Real.sqrt (2 * σ) / h_bound.L_f) * inverseSqrtPrefixSum k)
        ≤ (D + harmonicPrefixSum k) /
            ((Real.sqrt (2 * σ) / h_bound.L_f) * inverseSqrtPrefixSum k) := hdiv
      _ = (h_bound.L_f / Real.sqrt (2 * σ)) *
            ((D + harmonicPrefixSum k) / inverseSqrtPrefixSum k) := by
          field_simp [D, hLf_ne, hsqrt_ne]
  have hprefix_ratio :=
    harmonic_prefix_ratio_le_log_bound D hD_nonneg k
  have hcoeff_nonneg : 0 ≤ h_bound.L_f / Real.sqrt (2 * σ) := by
    exact div_nonneg (le_of_lt h_bound.L_f_pos) (by positivity)
  have hscaled :
      (h_bound.L_f / Real.sqrt (2 * σ)) * ((D + harmonicPrefixSum k) / inverseSqrtPrefixSum k) ≤
        (h_bound.L_f / Real.sqrt (2 * σ)) *
          ((D + 1 + Real.log ((k : ℝ) + 1)) / Real.sqrt ((k : ℝ) + 1)) := by
    exact mul_le_mul_of_nonneg_left hprefix_ratio hcoeff_nonneg
  exact calc
    best_achieved_function_value (fun y ↦ (f y).toReal) x k - fOpt
      ≤ (D +
            (h_bound.L_f ^ (2 : ℕ) / (2 * σ)) *
              Finset.sum (Finset.range (k + 1)) (fun n ↦ (t n) ^ (2 : ℕ))) /
          Finset.sum (Finset.range (k + 1)) (fun n ↦ t n) := by
            simpa [D] using hbase
    _ ≤ (h_bound.L_f / Real.sqrt (2 * σ)) *
          ((D + harmonicPrefixSum k) / inverseSqrtPrefixSum k) := hratio
    _ ≤ (h_bound.L_f / Real.sqrt (2 * σ)) *
          ((D + 1 + Real.log ((k : ℝ) + 1)) / Real.sqrt ((k : ℝ) + 1)) := hscaled
    _ = (h_bound.L_f / Real.sqrt (2 * σ)) *
          (B[ω] xStar (x 0) + 1 + Real.log ((k : ℝ) + 1)) /
          Real.sqrt ((k : ℝ) + 1) := by
        simp [D, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- For constrained mirror descent with uniformly bounded subgradients and a potential whose
real part is differentiable on its subdifferential domain, the adaptive stepsizes
`√(2σ) / (‖g_k‖ √(k + 1))`, with `L_f` as the fallback when `g_k = 0`, give the explicit
logarithmic-over-square-root bound on the running-best gap for `k ≥ 1` in terms of the
initial Bregman distance to any optimizer. -/
theorem best_gap_le_adaptive
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (hω : IsBregmanPotentialOn ω C σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_bound : SubgradientNormBoundOn f C)
    (h_traj :
      is_mirror_descent_trajectory (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    {xStar : E} (hxStar : xStar ∈ XStar)
    {k : ℕ} (hk : 1 ≤ k)
    (h_stepsize : t = mirror_descent_adaptive_stepsize h_bound.L_f σ g) :
    best_achieved_function_value (fun y ↦ (f y).toReal) x k - fOpt ≤
      (h_bound.L_f / Real.sqrt (2 * σ)) *
        (B[ω] xStar (x 0) + 1 + Real.log ((k : ℝ) + 1)) /
        Real.sqrt ((k : ℝ) + 1) := by
  -- Keep the actual `‖g_n‖` correction until after substituting the adaptive schedule.
  let D := B[ω] xStar (x 0)
  have hxStar_data : xStar ∈ C ∧ IsMinOn f C xStar := by
    simpa [h_problem.optimal_set_eq] using hxStar
  have hD_nonneg : 0 ≤ D := by
    exact (show 0 ≤ (σ / 2) * ‖xStar - x (0)‖ ^ 2 from
      mul_nonneg (div_nonneg hω.sigma_pos.le (by norm_num)) (sq_nonneg _)).trans
      (bregmanDistance_lower_quadratic_bound_of_strongConvexOn hω.strongConvexOn
        hxStar_data.1 (h_traj.mem_feasible_set (0))
        (hω_diff _ (mirrorDescent_memSubdifferentialDomain hω h_traj (0))))
  have hbase :=
    best_gap_le_with_norm_correction
      (h_problem := h_problem) (hω := hω) (hω_diff := hω_diff)
      (h_traj := h_traj) hxStar k
  have hcorr :
      (1 / (2 * σ)) *
          Finset.sum (Finset.range (k + 1))
            (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) ≤
        harmonicPrefixSum k :=
    adaptive_correction_le_harmonic_prefix
      (f := f) (ω := ω) (C := C) (hω := hω) (h_bound := h_bound) (h_stepsize := h_stepsize) k
  have hsum_lower :
      (Real.sqrt (2 * σ) / h_bound.L_f) * inverseSqrtPrefixSum k ≤
        Finset.sum (Finset.range (k + 1)) (fun n ↦ t n) :=
    adaptive_prefix_lower_bound
      (f := f) (ω := ω) (C := C) (XStar := XStar) (fOpt := fOpt)
      (x := x) (g := g) (t := t) h_problem h_bound h_traj h_stepsize k
  have hInv_pos : 0 < inverseSqrtPrefixSum k := by
    exact lt_of_lt_of_le (by positivity) (sqrt_le_inverseSqrtPrefixSum k)
  have hcoeff_pos : 0 < Real.sqrt (2 * σ) / h_bound.L_f := by
    have htwoσ_pos : 0 < 2 * σ := by
      nlinarith [hω.sigma_pos]
    have hsqrt_pos : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr htwoσ_pos
    exact div_pos hsqrt_pos h_bound.L_f_pos
  have hnum_nonneg :
      0 ≤ D +
        (1 / (2 * σ)) *
          Finset.sum (Finset.range (k + 1))
            (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) := by
    have hsum_nonneg :
        0 ≤ Finset.sum (Finset.range (k + 1))
          (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) := by
      exact Finset.sum_nonneg fun n hn ↦ mul_nonneg (sq_nonneg (t n)) (sq_nonneg ‖g n‖)
    have hcoeff_nonneg' : 0 ≤ 1 / (2 * σ) := by
      have htwoσ_pos : 0 < 2 * σ := by
        nlinarith [hω.sigma_pos]
      exact le_of_lt (one_div_pos.mpr htwoσ_pos)
    exact add_nonneg hD_nonneg (mul_nonneg hcoeff_nonneg' hsum_nonneg)
  have hratio :
      (D +
            (1 / (2 * σ)) *
              Finset.sum (Finset.range (k + 1))
                (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ))) /
          Finset.sum (Finset.range (k + 1)) (fun n ↦ t n) ≤
        (h_bound.L_f / Real.sqrt (2 * σ)) *
          ((D + harmonicPrefixSum k) / inverseSqrtPrefixSum k) := by
    have hfirst :
        (D +
              (1 / (2 * σ)) *
                Finset.sum (Finset.range (k + 1))
                  (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ))) /
            Finset.sum (Finset.range (k + 1)) (fun n ↦ t n) ≤
          (D +
              (1 / (2 * σ)) *
                Finset.sum (Finset.range (k + 1))
                  (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ))) /
            ((Real.sqrt (2 * σ) / h_bound.L_f) * inverseSqrtPrefixSum k) := by
      exact div_le_div_of_nonneg_left hnum_nonneg (mul_pos hcoeff_pos hInv_pos) hsum_lower
    have hsecond :
        (D +
              (1 / (2 * σ)) *
                Finset.sum (Finset.range (k + 1))
                  (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ))) /
            ((Real.sqrt (2 * σ) / h_bound.L_f) * inverseSqrtPrefixSum k) ≤
          (D + harmonicPrefixSum k) /
            ((Real.sqrt (2 * σ) / h_bound.L_f) * inverseSqrtPrefixSum k) := by
      have hden_nonneg :
          0 ≤ (Real.sqrt (2 * σ) / h_bound.L_f) * inverseSqrtPrefixSum k := by
        exact mul_nonneg hcoeff_pos.le hInv_pos.le
      simpa [add_assoc, add_left_comm, add_comm] using
        (div_le_div_of_nonneg_right (add_le_add_left hcorr D) hden_nonneg)
    calc
      (D +
            (1 / (2 * σ)) *
              Finset.sum (Finset.range (k + 1))
                (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ))) /
          Finset.sum (Finset.range (k + 1)) (fun n ↦ t n)
        ≤ (D + harmonicPrefixSum k) /
            ((Real.sqrt (2 * σ) / h_bound.L_f) * inverseSqrtPrefixSum k) := hfirst.trans hsecond
      _ = (h_bound.L_f / Real.sqrt (2 * σ)) *
            ((D + harmonicPrefixSum k) / inverseSqrtPrefixSum k) := by
          have hLf_ne : h_bound.L_f ≠ 0 := ne_of_gt h_bound.L_f_pos
          have htwoσ_pos : 0 < 2 * σ := by
            nlinarith [hω.sigma_pos]
          have hsqrt_pos : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr htwoσ_pos
          have hsqrt_ne : Real.sqrt (2 * σ) ≠ 0 := ne_of_gt hsqrt_pos
          field_simp [D, hLf_ne, hsqrt_ne]
  have hprefix_ratio :=
    harmonic_prefix_ratio_le_log_bound D hD_nonneg k
  have hcoeff_nonneg : 0 ≤ h_bound.L_f / Real.sqrt (2 * σ) := by
    exact div_nonneg (le_of_lt h_bound.L_f_pos) (by positivity)
  have hscaled :
      (h_bound.L_f / Real.sqrt (2 * σ)) * ((D + harmonicPrefixSum k) / inverseSqrtPrefixSum k) ≤
        (h_bound.L_f / Real.sqrt (2 * σ)) *
          ((D + 1 + Real.log ((k : ℝ) + 1)) / Real.sqrt ((k : ℝ) + 1)) := by
    exact mul_le_mul_of_nonneg_left hprefix_ratio hcoeff_nonneg
  calc
    best_achieved_function_value (fun y ↦ (f y).toReal) x k - fOpt
      ≤ (D +
            (1 / (2 * σ)) *
              Finset.sum (Finset.range (k + 1))
                (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ))) /
          Finset.sum (Finset.range (k + 1)) (fun n ↦ t n) := by
            simpa [D] using hbase
    _ ≤ (h_bound.L_f / Real.sqrt (2 * σ)) *
          ((D + harmonicPrefixSum k) / inverseSqrtPrefixSum k) := hratio
    _ ≤ (h_bound.L_f / Real.sqrt (2 * σ)) *
          ((D + 1 + Real.log ((k : ℝ) + 1)) / Real.sqrt ((k : ℝ) + 1)) := hscaled
    _ = (h_bound.L_f / Real.sqrt (2 * σ)) *
          (B[ω] xStar (x 0) + 1 + Real.log ((k : ℝ) + 1)) /
          Real.sqrt ((k : ℝ) + 1) := by
        simp [D, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

end ReasLib.Optimization.Algorithms.MirrorDescent

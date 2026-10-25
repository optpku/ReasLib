/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/
module
public import ReasLib.Optimization.Algorithms.MirrorDescent.MirrorDescent
public import ReasLib.Optimization.Algorithms.MirrorDescent.MirrorDescentStepsize
public import ReasLib.Analysis.Convex.Subdifferential.ContinuousSum
public import ReasLib.Analysis.Convex.Subdifferential.Within.Calculus
public import ReasLib.Analysis.Convex.Subdifferential.Within.Basic
public import ReasLib.Analysis.Convex.Subdifferential.Lipschitz
public import ReasLib.Analysis.Convex.StrongConvex
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.PSeries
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
    simpa only [mul_zero, add_zero] using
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

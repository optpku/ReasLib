/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Order.MonotoneConvergence
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.Series.SummationByParts
public import ReasLib.Lean.PrivateAccess
public import ReasLib.Optimization.Proximal.NonconvexEReal
public import ReasLib.Optimization.Algorithms.ProximalGradient.NonconvexDescent
public import ReasLib.Optimization.Algorithms.ProximalGradient.NonconvexConvergence
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.Subdifferential.Scaling
public import ReasLib.Optimization.Optimality.StationaryPoint
public import ReasLib.Optimization.Algorithms.ProximalGradient.Iteration

/-!
# Stationarity of proximal-gradient steps

For a proper lower semicontinuous convex penalty, vanishing of the gradient mapping
is equivalent to being a fixed point of the proximal-gradient operator and, at a
differentiable point of the smooth term, to stationarity of the composite objective.
With zero penalty the mapping reduces to the ordinary gradient.

For extended-real objectives with a potentially nonconvex penalty, a finite proximal
output has a Fréchet subgradient residual bounded by `(1 / t + L) * ‖y - x‖`.
This estimate gives strong limiting stationarity at finite, lower semicontinuous
limits of input-output pairs with steps bounded away from zero. It also applies
at cluster points of trajectories whose successive displacements vanish.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

noncomputable section

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {g : E → EReal} {L : NNReal}

theorem is_l_smooth_on.proximal_gradient_frechet_residual_ereal
    (hf : is_l_smooth_on f univ L) {x y : E} {t : ℝ} (ht : 0 < t)
    (hfinite : ∃ r : ℝ, g y = (r : EReal))
    (hp : y ∈ prox[fun u => (t : EReal)*g u] (x-t • gradient f x)) :
    toDualMap ℝ E (t⁻¹ • (x-y)+(gradient f y-gradient f x)) ∈
        frechetSubdifferential (fun u => g u+(f u : EReal)) y ∧
      ‖t⁻¹ • (x-y)+(gradient f y-gradient f x)‖ ≤
        (1/t+(L:ℝ))*‖y-x‖ := by
  refine ⟨proximal_frechet_residual_of_hasFDerivAt ht hfinite hp ?_,?_⟩
  · simpa only [toDual_apply_eq_toDualMap_apply] using
      (hf.1 y (mem_univ y)).hasGradientAt.hasFDerivAt
  · have hgrad := (is_l_smooth_on_iff_forall_norm_sub_le.mp hf).2 y (mem_univ y) x (mem_univ x)
    have h := norm_add_le (t⁻¹ • (x-y)) (gradient f y-gradient f x)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),norm_sub_rev x y] at h
    rw [one_div]
    nlinarith

/- Forward-backward outputs approaching the same finite LSC point as their inputs
have matching nonsmooth values. Steps need only be bounded away from zero;
no upper bound, small-step condition, convexity or full orbit is required. -/

theorem is_l_smooth_on.proximal_gradient_critical_of_tendsto_pair_ereal
    (hf : is_l_smooth_on f univ L) {x y : ℕ → E} {t : ℕ → ℝ} {p : E} {m : ℝ}
    (hm : 0 < m) (ht : ∀ n, m ≤ t n)
    (hx : Tendsto x atTop (𝓝 p)) (hy : Tendsto y atTop (𝓝 p))
    (hg : LowerSemicontinuousAt g p) (hfinite : ∃ r : ℝ, g p = (r : EReal))
    (hp : ∀ n, y n ∈ prox[fun u => (t n : EReal)*g u]
      (x n-t n • gradient f (x n))) :
    (0 : StrongDual ℝ E) ∈ strongLimitingSubdifferential
      (fun u => g u+(f u : EReal)) p := by
  have hgv := hf.proximal_gradient_tendsto_value_of_tendsto_pair_ereal hm ht hx hy hg hfinite hp
  have hfv : Tendsto (fun n => (f (y n) : EReal)) atTop (𝓝 (f p : EReal)) :=
    EReal.tendsto_coe.mpr (((hf.1 p (mem_univ p)).continuousAt.tendsto).comp hy)
  have hadd : ContinuousAt (fun q : EReal × EReal => q.1+q.2) (g p,(f p : EReal)) :=
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  have htotal := hadd.tendsto.comp (hgv.prodMk_nhds hfv)
  obtain ⟨r,hr⟩ := hfinite
  have htop : g p ≠ ⊤ := by rw [hr]; exact EReal.coe_ne_top _
  have hbot : g p ≠ ⊥ := by rw [hr]; exact EReal.coe_ne_bot _
  have hgood := (hgv.eventually (eventually_ne_nhds htop)).and
    (hgv.eventually (eventually_ne_nhds hbot))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hgood
  let v := fun n => (t (n+N))⁻¹ • (x (n+N)-y (n+N))+
    (gradient f (y (n+N))-gradient f (x (n+N)))
  have hres (n : ℕ) : toDualMap ℝ E (v n) ∈
      frechetSubdifferential (fun u => g u+(f u : EReal)) (y (n+N)) ∧
      ‖v n‖ ≤ (1/t (n+N)+(L:ℝ))*‖y (n+N)-x (n+N)‖ := by
    have hgfinite : ∃ s : ℝ, g (y (n+N)) = (s : EReal) :=
      ⟨(g (y (n+N))).toReal,(EReal.coe_toReal
        (hN (n+N) (by omega)).1 (hN (n+N) (by omega)).2).symm⟩
    exact hf.proximal_gradient_frechet_residual_ereal
      (lt_of_lt_of_le hm (ht (n+N))) hgfinite (hp (n+N))
  have hdelta : Tendsto (fun n => ‖y n-x n‖) atTop (𝓝 0) := by
    simpa using (hy.sub hx).norm
  have hv : Tendsto v atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => (hres n).2.trans ?_)
      (by simpa using ((tendsto_add_atTop_iff_nat N).mpr hdelta).const_mul (m⁻¹+(L:ℝ)))
    have hi : 1/t (n+N) ≤ m⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hm (ht (n+N))
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  refine ⟨r+f p,by dsimp only; rw [hr,←EReal.coe_add],fun n => y (n+N),
    (tendsto_add_atTop_iff_nat N).mpr hy,?_,fun n => toDualMap ℝ E (v n),?_,fun n => (hres n).1⟩
  · have h := (tendsto_add_atTop_iff_nat N).mpr htotal
    simpa only [Function.comp_def,hr,←EReal.coe_add] using h
  · simpa only [map_zero] using! ((toDualMap ℝ E).continuous.tendsto (0:E)).comp hv

/- A convergent forward-backward orbit has a limiting-critical EReal objective
limit when steps are bounded away from zero. No upper-step, convexity or KL
hypothesis is used. Finiteness and lower semicontinuity are needed only at the limit. -/

theorem is_l_smooth_on.proximal_gradient_critical_of_tendsto_ereal
    (hf : is_l_smooth_on f univ L) {z : ℕ → E} {t : ℕ → ℝ} {p : E} {m : ℝ}
    (hm : 0 < m) (ht : ∀ n, m ≤ t n) (hz : Tendsto z atTop (𝓝 p))
    (hg : LowerSemicontinuousAt g p) (hfinite : ∃ r : ℝ, g p = (r : EReal))
    (hp : ∀ n, z (n+1) ∈ prox[fun u => (t n : EReal)*g u]
      (z n-t n • gradient f (z n))) :
    (0 : StrongDual ℝ E) ∈ strongLimitingSubdifferential
      (fun u => g u+(f u : EReal)) p := by
  exact hf.proximal_gradient_critical_of_tendsto_pair_ereal hm ht hz
    ((tendsto_add_atTop_iff_nat 1).mpr hz) hg hfinite hp

/- Every finite-valued cluster point is limiting-critical when successive orbit
steps vanish. Full trajectory convergence, compactness and KL are not required. -/

theorem is_l_smooth_on.proximal_gradient_critical_of_mapClusterPt_ereal
    (hf : is_l_smooth_on f univ L) {z : ℕ → E} {t : ℕ → ℝ} {p : E} {m : ℝ}
    (hm : 0 < m) (ht : ∀ n, m ≤ t n)
    (hstep : Tendsto (fun n => ‖z (n+1)-z n‖) atTop (𝓝 0))
    (hcluster : MapClusterPt p atTop z) (hg : LowerSemicontinuousAt g p)
    (hfinite : ∃ r : ℝ, g p = (r : EReal))
    (hp : ∀ n, z (n+1) ∈ prox[fun u => (t n : EReal)*g u]
      (z n-t n • gradient f (z n))) :
    (0 : StrongDual ℝ E) ∈ strongLimitingSubdifferential
      (fun u => g u+(f u : EReal)) p := by
  obtain ⟨α,hα,hconv⟩ := hcluster.tendsto_subseq
  have hdiff : Tendsto (fun n => z (α n+1)-z (α n)) atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.mpr hstep).comp hα.tendsto_atTop
  have hnext : Tendsto (fun n => z (α n+1)) atTop (𝓝 p) := by
    simpa only [Function.comp_apply,sub_add_cancel,zero_add] using hdiff.add hconv
  exact hf.proximal_gradient_critical_of_tendsto_pair_ereal hm (fun n => ht (α n))
    hconv hnext hg hfinite (fun n => hp (α n))

/- Uniformly small positive EReal forward-backward steps have finite real
energy representatives and a positive common quadratic decrease coefficient.
No lower energy bound, positive lower step bound, convexity or LSC is required. -/

theorem is_l_smooth_on.proximal_gradient_critical_of_mapClusterPt_of_descent_ereal
    (hf : is_l_smooth_on f univ L) {z : ℕ → E} {t : ℕ → ℝ} {p : E} {m T A : ℝ}
    (hm : 0 < m) (hlower_step : ∀ n, m ≤ t n)
    (hupper : ∀ n, t n ≤ T) (hsmall : T*(L:ℝ) < 1)
    (hinit : ∃ r : ℝ, g (z 0) = (r : EReal))
    (hlower : ∀ n, (A : EReal) ≤ g (z n)+(f (z n) : EReal))
    (hc : MapClusterPt p atTop z) (hg : LowerSemicontinuousAt g p)
    (hfinite : ∃ r : ℝ, g p = (r : EReal))
    (hp : ∀ n, z (n+1) ∈ prox[fun u => (t n : EReal)*g u]
      (z n-t n • gradient f (z n))) :
    (0 : StrongDual ℝ E) ∈ strongLimitingSubdifferential
      (fun u => g u+(f u : EReal)) p := by
  have hs := hf.proximal_gradient_summable_step_squares_ereal
    (fun n => lt_of_lt_of_le hm (hlower_step n)) hupper hsmall hinit hlower hp
  have hstep : Tendsto (fun n => ‖z (n+1)-z n‖) atTop (𝓝 0) := by
    simpa using hs.tendsto_atTop_zero.sqrt
  exact hf.proximal_gradient_critical_of_mapClusterPt_ereal hm hlower_step hstep hc hg hfinite hp

/- Positive forward-backward steps satisfying the non-strict per-step smoothness
bound give a finite limit of the EReal objective values, provided the initial
value is finite and the orbit has a finite real lower energy bound.
There is no positive lower-step, uniform strict-step, LSC or convexity assumption. -/

end


open InnerProductSpace (toDual toDualMap)
open scoped Gradient Pointwise


section ZeroPenalty

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

-- Proof sketch: the constant zero function never takes the value `⊥`, every point lies in its
-- effective domain, it is continuous as an `EReal`-valued constant function, and its real-valued
-- restriction is convex on `Set.univ`.
omit [InnerProductSpace ℝ E] [ProperSpace E] in
-- Local instance justification (proof-local temporary data): this witness is needed only to instantiate the zero-penalty theorem locally.
local instance zero_isProperExtendedRealFunction :
    IsProperExtendedRealFunction (0 : E → EReal) := by
  refine
    { ne_bot := ?_
      effective_domain_nonempty := ?_ }
  · intro x
    simp
  · refine ⟨0, ?_⟩
    simp [effective_domain]

omit [InnerProductSpace ℝ E] [ProperSpace E] in
-- Local instance justification (proof-local temporary data): this witness is needed only to instantiate the zero-penalty theorem locally.
local instance zero_factLowerSemicontinuous : Fact (LowerSemicontinuous (0 : E → EReal)) := by
  refine ⟨?_⟩
  simpa using! (lowerSemicontinuous_const : LowerSemicontinuous (fun _ : E ↦ (0 : EReal)))

omit [ProperSpace E] in
-- Local instance justification (proof-local temporary data): this witness is needed only to instantiate the zero-penalty theorem locally.
local instance zero_factIsConvexFunction : Fact (is_convex_function (0 : E → EReal)) := by
  refine ⟨?_⟩
  refine (is_convex_function_iff_convexOn_toReal ?_).2 ?_
  · intro x hx
    simp
  · simpa [effective_domain] using
      (convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set E)))

-- Proof sketch: specialize the Chapter 10 owner `gradient_mapping` to the zero penalty and use
-- the Chapter 6 owner theorem `prox_zero_eq_singleton`, so `T_L^{f,0}(x) = x - (1 / L) ∇ f(x)`.
-- The residual `L • (x - T_L(x))` then collapses formally to the ambient gradient term
-- `∇ (fun y ↦ (f y).toReal) (x : E)`.
/-- The gradient mapping for a zero penalty equals the ambient gradient on the interior effective domain. -/
theorem gradient_mapping_zero_penalty_eq_gradient
    (f : E → EReal) (L : PosReal) (x : interior (effective_domain f)) :
    G[L, f, 0] x =
      ∇ (fun y ↦ (f y).toReal) (x : E) := by
  have hstep :
      proximal_gradient_step f (0 : E → EReal) (x : E) L =
        {(x : E) - (1 / L : ℝ) • ∇ (fun y ↦ (f y).toReal) (x : E)} := by
    simpa [proximal_gradient_step] using
      (prox_zero_eq_singleton ((x : E) - (1 / L : ℝ) • ∇ (fun y ↦ (f y).toReal) (x : E)))
  have hT :
      T[L, f, 0] x =
        (x : E) - (1 / L : ℝ) • ∇ (fun y ↦ (f y).toReal) (x : E) := by
    apply Set.singleton_injective
    calc
      {T[L, f, 0] x} = proximal_gradient_step f (0 : E → EReal) (x : E) L := by
        symm
        simpa using prox_grad_operator_eq_singleton f (0 : E → EReal) L x
      _ = {(x : E) - (1 / L : ℝ) • ∇ (fun y ↦ (f y).toReal) (x : E)} := hstep
  have hL :
      ((L : ℝ) * (1 / L : ℝ)) = 1 := by
    field_simp [show (L : ℝ) ≠ 0 by exact (PosReal.coe_pos L).ne']
  calc
    G[L, f, 0] x = (L : ℝ) • ((x : E) - T[L, f, 0] x) :=
      gradient_mapping_apply f (0 : E → EReal) L x
    _ = (L : ℝ) • ((1 / L : ℝ) • ∇ (fun y ↦ (f y).toReal) (x : E)) := by
      rw [hT]
      simp
    _ = ∇ (fun y ↦ (f y).toReal) (x : E) := by
      rw [smul_smul, hL, one_smul]

end ZeroPenalty

section StationaryPoint

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {f g : E → EReal} [IsProperExtendedRealFunction g]
  [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]

/-- Vanishing of the gradient mapping is equivalent to the fixed-point equation for the proximal-gradient operator. -/
lemma gradient_mapping_eq_zero_iff_fixed_point
    (L : PosReal) (x : interior (effective_domain f)) :
    G[L, f, g] x = 0 ↔
      T[L, f, g] x = (x : E) := by
  constructor
  · intro hG
    -- The residual can vanish only if the prox-grad displacement itself is zero.
    rw [gradient_mapping_apply] at hG
    have hsub : ((x : E) - T[L, f, g] x) = 0 := by
      rcases smul_eq_zero.mp hG with hL | hsub
      · exact False.elim ((PosReal.coe_pos L).ne' hL)
      · exact hsub
    exact sub_eq_zero.mp hsub |> Eq.symm
  · intro hT
    -- Conversely, a fixed point makes the residual formula collapse to zero immediately.
    rw [gradient_mapping_apply, hT]
    simp

/-- Positive scaling transports the negative-gradient subdifferential condition to the unscaled penalty. -/
lemma scaled_neg_gradient_mem_scaled_subdifferential_iff
    (L : PosReal) (x : E) :
    (((1 / L : ℝ) •
        (-toDual ℝ E (∇ (fun y ↦ (f y).toReal) x) : Module.Dual ℝ E)) :
          Module.Dual ℝ E) ∈
      subdifferential ((((1 / L : PosReal) : EReal) • g)) x ↔
        (-toDual ℝ E (∇ (fun y ↦ (f y).toReal) x) : Module.Dual ℝ E) ∈
          subdifferential g x := by
  have hL_pos : 0 < (1 / L : ℝ) := one_div_pos.mpr (PosReal.coe_pos L)
  have hscaled :
      subdifferential ((((1 / L : PosReal) : EReal) • g)) x =
        (1 / L : ℝ) • subdifferential g x := by
    simpa [Pi.smul_apply, smul_eq_mul] using
      (subdifferential_pos_real_mul g (1 / L : ℝ) hL_pos x)
  have hL_ne : (1 / L : ℝ) ≠ 0 := ne_of_gt hL_pos
  have hmul_inv : ((L : ℝ) * (L : ℝ)⁻¹) = 1 := by
    exact mul_inv_cancel₀ (PosReal.coe_pos L).ne'
  -- Rewrite the scaled subdifferential as a pointwise scalar multiple and cancel the scalar.
  constructor
  · intro hmem
    rw [hscaled, Set.mem_smul_set_iff_inv_smul_mem₀ hL_ne
      (subdifferential g x)
      ((1 / L : ℝ) • (-toDual ℝ E (∇ (fun y ↦ (f y).toReal) x) : Module.Dual ℝ E))] at hmem
    simpa [one_div, smul_smul, hmul_inv] using hmem
  · intro hmem
    rw [hscaled, Set.mem_smul_set_iff_inv_smul_mem₀ hL_ne
      (subdifferential g x)
      ((1 / L : ℝ) • (-toDual ℝ E (∇ (fun y ↦ (f y).toReal) x) : Module.Dual ℝ E))]
    simpa [one_div, smul_smul, hmul_inv] using hmem

/-- A singleton proximal-gradient step at a point is equivalent to negative-gradient subdifferential membership. -/
lemma step_eq_singleton_iff_neg_gradient_mem_subdifferential
    (L : PosReal) (x : interior (effective_domain f)) :
    proximal_gradient_step f g (x : E) L = {(x : E)} ↔
      (-toDual ℝ E (∇ (fun y ↦ (f y).toReal) (x : E)) : Module.Dual ℝ E) ∈
        subdifferential g (x : E) := by
  let hg_closed : LowerSemicontinuous g := Fact.out
  let hg_convex : is_convex_function g := Fact.out
  let hg_scaled :=
    scaled_function_proper_closed_convex_of_pos g inferInstance hg_closed hg_convex (1 / L)
  -- Apply the second prox theorem to the scaled penalty at the forward gradient point.
  have hprox :
      proximal_gradient_step f g (x : E) L = {(x : E)} ↔
        toDualMap ℝ E
            (((x : E) - (1 / L : ℝ) • ∇ (fun y ↦ (f y).toReal) (x : E)) - (x : E)) ∈
          strongDualSubdifferential ((((1 / L : PosReal) : EReal) • g)) (x : E) := by
    simpa [proximal_gradient_step] using
      (prox_eq_singleton_iff_toDualMap_sub_mem_strongDualSubdifferential
        ((((1 / L : PosReal) : EReal) • g))
        hg_scaled.1 hg_scaled.2.2
        ((x : E) - (1 / L : ℝ) • ∇ (fun y ↦ (f y).toReal) (x : E))
        (x : E))
  have hsub :
      proximal_gradient_step f g (x : E) L = {(x : E)} ↔
        (((1 / L : ℝ) •
            (-toDual ℝ E (∇ (fun y ↦ (f y).toReal) (x : E)) : Module.Dual ℝ E)) :
              Module.Dual ℝ E) ∈
          subdifferential ((((1 / L : PosReal) : EReal) • g)) (x : E) := by
    -- Route correction: rewrite the strong-dual conclusion into the Chapter 3 subdifferential
    -- owner before removing the positive scaling factor.
    simpa [mem_strongDualSubdifferential, InnerProductSpace.toDual_apply_eq_toDualMap_apply,
      sub_eq_add_neg, smul_neg, neg_smul] using hprox
  calc
    proximal_gradient_step f g (x : E) L = {(x : E)} ↔
        (((1 / L : ℝ) •
            (-toDual ℝ E (∇ (fun y ↦ (f y).toReal) (x : E)) : Module.Dual ℝ E)) :
              Module.Dual ℝ E) ∈
          subdifferential ((((1 / L : PosReal) : EReal) • g)) (x : E) := hsub
    _ ↔
        (-toDual ℝ E (∇ (fun y ↦ (f y).toReal) (x : E)) : Module.Dual ℝ E) ∈
          subdifferential g (x : E) :=
      scaled_neg_gradient_mem_scaled_subdifferential_iff L (x : E)

/-- For a proper closed convex penalty, vanishing of the gradient mapping is equivalent to stationarity at a differentiable point. -/
theorem gradient_mapping_eq_zero_iff_is_stationary_point
    (L : PosReal) (xStar : interior (effective_domain f))
    (hdiff : is_differentiable_at f (xStar : E)) :
    G[L, f, g] xStar = 0 ↔
      is_stationary_point f g (xStar : E) := by
  rw [is_stationary_point_iff]
  constructor
  · intro hG
    have hfixed :
        T[L, f, g] xStar = (xStar : E) :=
      (gradient_mapping_eq_zero_iff_fixed_point L xStar).mp hG
    have hstep :
        proximal_gradient_step f g (xStar : E) L = {(xStar : E)} := by
      -- The fixed-point form is converted back to the textbook singleton proximal step.
      calc
        proximal_gradient_step f g (xStar : E) L = {T[L, f, g] xStar} := by
          simpa using prox_grad_operator_eq_singleton f g L xStar
        _ = {(xStar : E)} := by rw [hfixed]
    -- The second prox theorem now gives the subgradient part of stationarity.
    exact
      ⟨hdiff,
        (step_eq_singleton_iff_neg_gradient_mem_subdifferential
          L xStar).mp hstep⟩
  · rintro ⟨_, hstationary⟩
    have hstep :
        proximal_gradient_step f g (xStar : E) L = {(xStar : E)} :=
      (step_eq_singleton_iff_neg_gradient_mem_subdifferential
        L xStar).mpr hstationary
    have hfixed :
        T[L, f, g] xStar = (xStar : E) := by
      -- Singleton identification recovers the prox-grad fixed-point equation.
      apply Set.singleton_injective
      calc
        {T[L, f, g] xStar} = proximal_gradient_step f g (xStar : E) L := by
          symm
          simpa using prox_grad_operator_eq_singleton f g L xStar
        _ = {(xStar : E)} := hstep
    -- Returning through the residual/fixed-point equivalence closes the loop.
    exact
      (gradient_mapping_eq_zero_iff_fixed_point L xStar).mpr hfixed

end StationaryPoint


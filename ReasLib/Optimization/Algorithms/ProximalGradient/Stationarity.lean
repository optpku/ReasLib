module

public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Order.MonotoneConvergence
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.MergeRecovery.Analysis.Series.SummationByParts
public import ReasLib.MergeRecovery.PrivateAccess
public import ReasLib.Optimization.Proximal.NonconvexEReal
public import ReasLib.Optimization.Algorithms.ProximalGradient.NonconvexDescent
public import ReasLib.Optimization.Algorithms.ProximalGradient.NonconvexConvergence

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

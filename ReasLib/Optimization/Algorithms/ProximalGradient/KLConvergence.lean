/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Tactic
public import ReasLib.Analysis.KurdykaLojasiewicz.Convergence
public import ReasLib.Lean.PrivateAccess
public import ReasLib.Optimization.Algorithms.ProximalGradient.NonconvexDescent
public import ReasLib.Optimization.Algorithms.ProximalGradient.NonconvexConvergence
public import ReasLib.Optimization.Algorithms.ProximalGradient.Stationarity

/-!
# Kurdyka–Łojasiewicz convergence of proximal gradient

For a smooth term and an extended-real penalty, the proximal step bounds the distance
from zero to the strong limiting subdifferential by a constant times the step length.
With uniformly bounded positive step sizes below the smoothness threshold, this estimate
and sufficient decrease give finite total length under the Kurdyka–Łojasiewicz condition
at the cluster points of a relatively compact orbit. The orbit converges to a limiting
critical point.

A separate uniform square-root inequality along the orbit gives geometric rates for
the energy and for convergence in norm.
-/

@[expose] public section

section
noncomputable section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {g : E → EReal} {L : NNReal}

/- Shared norm-dual relative slope estimate for finite EReal proximal steps. -/
private theorem is_l_smooth_on.proximal_gradient_limiting_slope_bound_ereal
    (hf : is_l_smooth_on f univ L) {z : ℕ → E} {t : ℕ → ℝ} {m : ℝ}
    (hm : 0 < m) (ht : ∀ n, m ≤ t n)
    (hfinite : ∀ n, ∃ r : ℝ, g (z (n+1)) = (r:EReal))
    (hp : ∀ n, z (n+1) ∈ prox[fun v => (t n:EReal)*g v]
      (z n-t n • gradient f (z n))) :
    ∀ n, Metric.infEDist 0
      (strongLimitingSubdifferential (fun v => g v+(f v:EReal)) (z (n+1))) ≤
      ENNReal.ofReal ((m⁻¹+(L:ℝ))*dist (z (n+1)) (z n)) := by
  intro n
  obtain ⟨hmem,hnorm⟩ := hf.proximal_gradient_frechet_residual_ereal (lt_of_lt_of_le hm (ht n)) (hfinite n) (hp n)
  have hmem' := frechetSubdifferential_subset_strongLimitingSubdifferential _ _ hmem
  have h := Metric.infEDist_le_edist_of_mem (x := (0 : StrongDual ℝ E)) hmem'
  rw [edist_dist,dist_zero_left,(toDualMap ℝ E).norm_map] at h
  have hi : 1/t n ≤ m⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hm (ht n)
  have hb : (1/t n+(L:ℝ))*‖z (n+1)-z n‖ ≤ (m⁻¹+(L:ℝ))*dist (z (n+1)) (z n) := by
    rw [dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  exact h.trans (ENNReal.ofReal_le_ofReal (hnorm.trans hb))

/- A compact EReal forward-backward orbit has finite total length under KL
at its LSC cluster points. Variable steps need not converge. The slope is the
norm-dual distance to the value-attentive strong limiting subdifferential. -/
theorem is_l_smooth_on.proximal_gradient_summable_steps_kl_ereal
    (hf : is_l_smooth_on f univ L) {z : ℕ → E} {t : ℕ → ℝ} {m T A : ℝ}
    (hm : 0 < m) (ht : ∀ n, m ≤ t n)
    (hupper : ∀ n, t n ≤ T) (hsmall : T*(L:ℝ) < 1)
    (hinit : ∃ r : ℝ, g (z 0) = (r:EReal))
    (hlower : ∀ n, (A:EReal) ≤ g (z n)+(f (z n):EReal))
    (hcompact : IsCompact (closure (range z)))
    (hg : ∀ p, MapClusterPt p atTop z → LowerSemicontinuousAt g p)
    (hKL : ∀ p, MapClusterPt p atTop z →
      HasKLAtEReal (fun u => g u+(f u:EReal))
        (fun u => Metric.infEDist 0 (strongLimitingSubdifferential (fun v => g v+(f v:EReal)) u)) p)
    (hp : ∀ n, z (n+1) ∈ prox[fun u => (t n:EReal)*g u]
      (z n-t n • gradient f (z n))) : Summable (fun n => ‖z (n+1)-z n‖) := by
  have hpos (n : ℕ) : 0 < t n := lt_of_lt_of_le hm (ht n)
  have hbot (n : ℕ) : g (z n) ≠ ⊥ := by
    intro he
    have h := hlower n
    rw [he,EReal.bot_add] at h
    exact EReal.coe_ne_bot A (le_bot_iff.mp h)
  obtain ⟨r,μ,hr,hμ,hdescent⟩ :=
    hf.proximal_gradient_sufficient_descent_ereal hpos hupper hsmall hinit hbot hp
  have hfinite (p : E) (hc : MapClusterPt p atTop z) : ∃ r : ℝ, g p = (r:EReal) := by
    obtain ⟨a,ha,_⟩ := hKL p hc
    change g p+(f p:EReal) = (a:EReal) at ha
    have htop : g p ≠ ⊤ := by
      intro he
      rw [he,EReal.top_add_coe] at ha
      exact EReal.coe_ne_top a ha.symm
    have hbot : g p ≠ ⊥ := by
      intro he
      rw [he,EReal.bot_add] at ha
      exact EReal.coe_ne_bot a ha.symm
    obtain ⟨b,hb⟩ := EReal.canLift.prf (g p) ⟨htop,hbot⟩
    exact ⟨b,hb.symm⟩
  let u := fun n => f (z n)+r n
  have hF (n : ℕ) : g (z n)+(f (z n):EReal) = (u n:EReal) := by
    dsimp only [u]
    rw [hr n,←EReal.coe_add,add_comm]
  have hperstep (n : ℕ) : t n*(L:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (hupper n) L.coe_nonneg).trans hsmall.le
  obtain ⟨ℓ,hvalue⟩ := hf.proximal_gradient_exists_value_limit_ereal hpos hperstep hinit hlower hp
  have hreal : Tendsto u atTop (𝓝 ℓ) :=
    EReal.tendsto_coe.mp (by simpa only [hF] using hvalue)
  have hcluster (p : E) (hc : MapClusterPt p atTop z) : g p+(f p:EReal) = (ℓ:EReal) :=
    tendsto_nhds_unique
      (hf.proximal_gradient_tendsto_value_of_mapClusterPt_of_descent_ereal
        hm ht hupper hsmall hinit hlower hc (hg p hc) (hfinite p hc) hp) hvalue
  let β := m⁻¹+(L:ℝ)
  have hβ : 0 ≤ β := add_nonneg (inv_nonneg.mpr hm.le) L.coe_nonneg
  have hslope := hf.proximal_gradient_limiting_slope_bound_ereal hm ht
    (fun n => ⟨r (n+1),hr (n+1)⟩) hp
  have hs := summable_dist_of_kl_ereal_of_compact hcompact hμ hβ hF
    (fun n => by simpa only [dist_eq_norm,u] using hdescent n) hslope hreal hcluster hKL
  simpa only [dist_eq_norm] using hs

/- The KL finite-length orbit converges to one point which is limiting critical
for the same EReal objective. Completeness is used for norm convergence; no finite
dimensionality, convexity or step convergence is assumed. -/
theorem is_l_smooth_on.proximal_gradient_tendsto_critical_kl_ereal
    (hf : is_l_smooth_on f univ L) {z : ℕ → E} {t : ℕ → ℝ} {m T A : ℝ}
    (hm : 0 < m) (ht : ∀ n, m ≤ t n)
    (hupper : ∀ n, t n ≤ T) (hsmall : T*(L:ℝ) < 1)
    (hinit : ∃ r : ℝ, g (z 0) = (r:EReal))
    (hlower : ∀ n, (A:EReal) ≤ g (z n)+(f (z n):EReal))
    (hcompact : IsCompact (closure (range z)))
    (hg : ∀ p, MapClusterPt p atTop z → LowerSemicontinuousAt g p)
    (hKL : ∀ p, MapClusterPt p atTop z →
      HasKLAtEReal (fun u => g u+(f u:EReal))
        (fun u => Metric.infEDist 0 (strongLimitingSubdifferential (fun v => g v+(f v:EReal)) u)) p)
    (hp : ∀ n, z (n+1) ∈ prox[fun u => (t n:EReal)*g u]
      (z n-t n • gradient f (z n))) :
    ∃ p, Tendsto z atTop (𝓝 p) ∧
      Tendsto (fun n => g (z n)+(f (z n):EReal)) atTop (𝓝 (g p+(f p:EReal))) ∧
      (0 : StrongDual ℝ E) ∈ strongLimitingSubdifferential (fun u => g u+(f u:EReal)) p := by
  have hs := hf.proximal_gradient_summable_steps_kl_ereal
    hm ht hupper hsmall hinit hlower hcompact hg hKL hp
  have hd : Summable (fun n => dist (z n) (z (n+1))) := by
    simpa only [dist_eq_norm'] using hs
  obtain ⟨p,hconv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hd)
  have hc : MapClusterPt p atTop z := hconv.mapClusterPt
  obtain ⟨a,ha,_⟩ := hKL p hc
  change g p+(f p:EReal) = (a:EReal) at ha
  have htop : g p ≠ ⊤ := by
    intro he
    rw [he,EReal.top_add_coe] at ha
    exact EReal.coe_ne_top a ha.symm
  have hbot : g p ≠ ⊥ := by
    intro he
    rw [he,EReal.bot_add] at ha
    exact EReal.coe_ne_bot a ha.symm
  obtain ⟨b,hb⟩ := EReal.canLift.prf (g p) ⟨htop,hbot⟩
  exact ⟨p,hconv,hf.proximal_gradient_tendsto_value_of_mapClusterPt_of_descent_ereal
    hm ht hupper hsmall hinit hlower hc (hg p hc) ⟨b,hb.symm⟩ hp,
    hf.proximal_gradient_critical_of_tendsto_ereal hm ht hconv (hg p hc) ⟨b,hb.symm⟩ hp⟩


/- Uniform square-root KL along a finite-valued EReal forward-backward orbit
implies geometric energy and same-point norm convergence rates. Variable steps
need not converge. The supplied real energies represent only orbit values.
Neither compactness, convexity nor semicontinuity is needed for this rate;
criticality of the limit requires its separate value/LSC hypotheses. -/
theorem is_l_smooth_on.proximal_gradient_geometric_rate_ereal
    (hf : is_l_smooth_on f univ L) {z : ℕ → E} {t u : ℕ → ℝ} {m T A ℓ : ℝ}
    (hm : 0 < m) (ht : ∀ n, m ≤ t n)
    (hupper : ∀ n, t n ≤ T) (hsmall : T*(L:ℝ) < 1) (hA : 0 < A)
    (hu : ∀ n, g (z n)+(f (z n):EReal) = (u n:EReal))
    (hlower : ∀ n, ℓ ≤ u n)
    (hKL : ∀ n, ℓ < u (n+1) →
      1 ≤ ENNReal.ofReal (A/(2*Real.sqrt (u (n+1)-ℓ)))*
        Metric.infEDist 0 (strongLimitingSubdifferential (fun v => g v+(f v:EReal)) (z (n+1))))
    (hp : ∀ n, z (n+1) ∈ prox[fun v => (t n:EReal)*g v]
      (z n-t n • gradient f (z n))) :
    let μ := (1/T-(L:ℝ))/2
    0 < μ ∧
      let q := A^2*(m⁻¹+(L:ℝ))^2/(4*μ+A^2*(m⁻¹+(L:ℝ))^2)
      0 ≤ q ∧ q < 1 ∧ (∀ n, u n-ℓ ≤ (u 0-ℓ)*q^n) ∧
        ∃ p, Tendsto z atTop (𝓝 p) ∧
          ∀ n, ‖z n-p‖ ≤ Real.sqrt ((u 0-ℓ)/μ)*(Real.sqrt q)^n/(1-Real.sqrt q) := by
  have hpos (n : ℕ) : 0 < t n := lt_of_lt_of_le hm (ht n)
  have hbot (n : ℕ) : g (z n) ≠ ⊥ := by
    intro he
    have hh := hu n
    rw [he,EReal.bot_add] at hh
    exact EReal.coe_ne_bot (u n) hh.symm
  have htop : g (z 0) ≠ ⊤ := by
    intro he
    have hh := hu 0
    rw [he,EReal.top_add_coe] at hh
    exact EReal.coe_ne_top (u 0) hh.symm
  obtain ⟨r0,hr0⟩ := EReal.canLift.prf (g (z 0)) ⟨htop,hbot 0⟩
  obtain ⟨r,hr,he⟩ := hf.proximal_gradient_orbit_energy_ereal hpos ⟨r0,hr0.symm⟩ hbot hp
  have hT : 0 < T := lt_of_lt_of_le (hpos 0) (hupper 0)
  let μ := (1/T-(L:ℝ))/2
  have hμ : 0 < μ := by
    have hh : (L:ℝ) < 1/T := (lt_div_iff₀ hT).mpr (by nlinarith)
    dsimp [μ]
    linarith
  have hdescent (n : ℕ) : μ*‖z (n+1)-z n‖^2 ≤
      (f (z n)+r n)-(f (z (n+1))+r (n+1)) := by
    have hcoef := one_div_le_one_div_of_le (hpos n) (hupper n)
    have hd := he n
    dsimp [μ]
    nlinarith [sq_nonneg ‖z (n+1)-z n‖]
  have hru (n : ℕ) : f (z n)+r n=u n := by
    have hh := hu n
    rw [hr n,←EReal.coe_add] at hh
    simpa only [add_comm] using EReal.coe_injective hh
  have hslope := hf.proximal_gradient_limiting_slope_bound_ereal hm ht
    (fun n => ⟨r (n+1),hr (n+1)⟩) hp
  have hrate := tendsto_geometric_of_sqrt_kl_descent
    (z := z) (e := fun n => u n-ℓ)
    (slope := fun n => Metric.infEDist 0
      (strongLimitingSubdifferential (fun v => g v+(f v:EReal)) (z n)))
    hμ (add_nonneg (inv_nonneg.mpr hm.le) L.coe_nonneg) hA
    (fun n => sub_nonneg.mpr (hlower n))
    (fun n => by simpa only [dist_eq_norm,hru,sub_sub_sub_cancel_right] using hdescent n)
    hslope (fun n hn => hKL n (by linarith))
  refine ⟨hμ,?_⟩
  simpa only [dist_eq_norm] using hrate

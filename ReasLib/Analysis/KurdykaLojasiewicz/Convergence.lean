/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Order.MonotoneConvergence
public import ReasLib.Analysis.KurdykaLojasiewicz.Desingularizer
public import ReasLib.Analysis.KurdykaLojasiewicz.Uniform
public import ReasLib.Analysis.Series.SummationByParts

/-!
# Finite length and geometric convergence from Kurdyka–Łojasiewicz inequalities

A scalar descent estimate combines sufficient decrease, a bound on the
slope by the preceding step, and a Kurdyka–Łojasiewicz inequality to show
that the step lengths are summable. On a trajectory with compact closure and
a common cluster value, the inequality is needed only at the cluster points.
The finite-length result applies to both real and extended-real objectives
with finite trajectory values.

Square-root desingularizers give explicit geometric bounds for energy gaps
and steps. Summing the step bounds gives a geometric distance estimate to
the limit, including when the square-root inequality is available locally
at cluster points of a compact trajectory.
-/

@[expose] public section

section
open Set

private lemma desingularizer_tangent_bound {φ : ℝ → ℝ} {η x y : ℝ}
    (hφ : IsKLDesingularizer φ η) (hx : x ∈ Ioo 0 η) (hy : y ∈ Ioo 0 η) :
    deriv φ x * (x-y) ≤ φ x-φ y := by
  have hd := differentiableAt_of_deriv_ne_zero (hφ.2.2.2.2 _ hx).ne'
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have h := ConcaveOn.slope_le_deriv hφ.1
      (Ioo_subset_Ico_self hx) (Ioo_subset_Ico_self hy) hlt hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at h
    linarith
  · simp [heq]
  · have h := ConcaveOn.deriv_le_slope hφ.1
      (Ioo_subset_Ico_self hy) (Ioo_subset_Ico_self hx) hgt hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at h
    linarith

/- A KL inequality and a relative slope bound turn sufficient decrease into
finite length. This scalar criterion is independent of an algorithm, a space,
or a particular subdifferential; the slope may be extended real. -/
theorem IsKLDesingularizer.summable_of_descent_of_slope_bound
    {φ : ℝ → ℝ} {η L μ β : ℝ} {u a : ℕ → ℝ} {slope : ℕ → ENNReal}
    (hφ : IsKLDesingularizer φ η) (hμ : 0 < μ) (hβ : 0 ≤ β)
    (ha : ∀ n, 0 ≤ a n) (hband : ∀ n, u n-L ∈ Ioo 0 η)
    (hdescent : ∀ n, μ * a (n+1)^2 ≤ u n-u (n+1))
    (hslope : ∀ n, slope n ≤ ENNReal.ofReal (β * a n))
    (hKL : ∀ n, 1 ≤ ENNReal.ofReal (deriv φ (u n-L)) * slope n) : Summable a := by
  let V := fun n => φ (u n-L)
  let C := β/μ
  have hC : 0 ≤ C := div_nonneg hβ hμ.le
  apply Real.summable_of_nonneg_of_two_mul_le_add_sub
    (V := V) (L := 0) ha (fun n => (hφ.pos (hband n)).le) hC
  intro n
  let d := deriv φ (u n-L)
  let Δ := V n-V (n+1)
  have hd : 0 < d := hφ.2.2.2.2 _ (hband n)
  have hdrop : 0 ≤ u n-u (n+1) :=
    (mul_nonneg hμ.le (sq_nonneg _)).trans (hdescent n)
  have htangent : d * (u n-u (n+1)) ≤ Δ := by
    simpa only [sub_sub_sub_cancel_right] using
      desingularizer_tangent_bound hφ (hband n) (hband (n+1))
  have hΔ : 0 ≤ Δ := (mul_nonneg hd.le hdrop).trans htangent
  have hrelative : 1 ≤ β * a n * d := by
    have h := (hKL n).trans (mul_le_mul_right (hslope n) _)
    rw [← ENNReal.ofReal_mul hd.le, ENNReal.one_le_ofReal] at h
    nlinarith
  have hsq : a (n+1)^2 ≤ (C*Δ)*a n := by
    calc
      a (n+1)^2 ≤ (u n-u (n+1))/μ := (le_div_iff₀ hμ).mpr (by nlinarith [hdescent n])
      _ ≤ ((u n-u (n+1))/μ)*(β*a n*d) :=
        le_mul_of_one_le_right (div_nonneg hdrop hμ.le) hrelative
      _ = (C*a n)*(d*(u n-u (n+1))) := by dsimp [C]; ring
      _ ≤ (C*a n)*Δ := mul_le_mul_of_nonneg_left htangent (mul_nonneg hC (ha n))
      _ = (C*Δ)*a n := by ring
  have htwo := two_mul_le_add_of_sq_le_mul (mul_nonneg hC hΔ) (ha n) hsq
  dsimp [Δ] at htwo
  linarith

open Filter Topology

/- Compactness and a common cluster value lift the scalar KL descent criterion
into finite length in a metric space. Only cluster points need satisfy KL. -/
theorem summable_dist_of_kl_of_compact {X : Type*} [PseudoMetricSpace X]
    {z : ℕ → X} {f : X → ℝ} {slope : X → ENNReal} {μ β L : ℝ}
    (hcompact : IsCompact (closure (range z))) (hμ : 0 < μ) (hβ : 0 ≤ β)
    (hdescent : ∀ n, μ * dist (z (n+1)) (z n)^2 ≤ f (z n)-f (z (n+1)))
    (hslope : ∀ n, slope (z (n+1)) ≤ ENNReal.ofReal (β * dist (z (n+1)) (z n)))
    (hvalue : Tendsto (fun n => f (z n)) atTop (𝓝 L))
    (hcluster : ∀ p, MapClusterPt p atTop z → f p = L)
    (hKL : ∀ p, MapClusterPt p atTop z → HasKLAt f slope p) :
    Summable (fun n => dist (z (n+1)) (z n)) := by
  have hmono : Antitone (fun n => f (z n)) := antitone_nat_of_succ_le (fun n => by
    have h := hdescent n
    have hp := mul_nonneg hμ.le (sq_nonneg (dist (z (n+1)) (z n)))
    linarith)
  have hge (n : ℕ) : L ≤ f (z n) := hmono.le_of_tendsto hvalue n
  by_cases hpos : ∀ n, L < f (z n)
  · let Ω := {p | MapClusterPt p atTop z}
    have hmem : ∀ᶠ n in atTop, z n ∈ closure (range z) :=
      Eventually.of_forall (fun n => subset_closure (mem_range_self n))
    have hΩ : IsCompact Ω := hcompact.of_isClosed_subset isClosed_setOfPred_clusterPt
      (fun _ hp => isClosed_closure.mem_of_mapClusterPt hp hmem)
    obtain ⟨p,_,hp⟩ := hcompact.exists_mapClusterPt_of_frequently hmem.frequently
    have hpΩ : p ∈ Ω := hp
    obtain ⟨ε,hε,η,hη,φ,hφ,hineq⟩ := hΩ.exists_uniform_kl_inequality hKL
      (fun a ha b hb => (hcluster a ha).trans (hcluster b hb).symm)
    have hnear : ∀ᶠ n in atTop, z n ∈ Metric.thickening ε Ω :=
      (hcompact.tendsto_nhdsSet_of_mapClusterPt hmem (fun _ _ hx => hx)).eventually
        (Metric.thickening_mem_nhdsSet Ω hε)
    have htop : ∀ᶠ n in atTop, f (z n) < L+η := hvalue.eventually_lt_const (by linarith)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hnear.and htop)
    let u := fun n => f (z (n+N+1))
    let a := fun n => dist (z (n+N+1)) (z (n+N))
    have hband (n : ℕ) : u n-L ∈ Ioo 0 η := by
      have hh := (hN (n+N+1) (by omega)).2
      constructor <;> dsimp [u] <;> linarith [hpos (n+N+1)]
    have hd (n : ℕ) : μ * a (n+1)^2 ≤ u n-u (n+1) := by
      simpa only [a,u,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hdescent (n+N+1)
    have hs (n : ℕ) : slope (z (n+N+1)) ≤ ENNReal.ofReal (β*a n) := hslope (n+N)
    have hk (n : ℕ) : 1 ≤ ENNReal.ofReal (deriv φ (u n-L))*slope (z (n+N+1)) := by
      have hh := hN (n+N+1) (by omega)
      have he := hcluster p hp
      simpa only [u,he] using hineq p hpΩ (z (n+N+1)) ⟨hh.1,by constructor <;> linarith [hpos (n+N+1)]⟩
    have hsum : Summable a := hφ.summable_of_descent_of_slope_bound hμ hβ
      (fun _ => dist_nonneg) hband hd hs hk
    exact (summable_nat_add_iff N).mp (by simpa only [a,Nat.add_assoc] using hsum)
  · push Not at hpos
    obtain ⟨N,hN⟩ := hpos
    have heq (n : ℕ) (hn : N ≤ n) : f (z n) = L :=
      le_antisymm ((hmono hn).trans hN) (hge n)
    have hz (n : ℕ) : dist (z (n+N+1)) (z (n+N)) = 0 := by
      have h := hdescent (n+N)
      rw [heq _ (by omega),heq _ (by omega),sub_self] at h
      have hs : dist (z (n+N+1)) (z (n+N))^2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right h hμ) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hs
    apply (summable_nat_add_iff N).mp
    simpa only [hz] using (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))

/- Finite EReal orbit values, sufficient descent, relative slope control and KL
at a common finite cluster level imply finite length. Only the orbit and cluster
values are represented in the auxiliary scalar proof; infinite values elsewhere
are never converted into objective values. -/
theorem summable_dist_of_kl_ereal_of_compact {X : Type*} [PseudoMetricSpace X]
    {z : ℕ → X} {F : X → EReal} {slope : X → ENNReal} {u : ℕ → ℝ} {μ β ℓ : ℝ}
    (hcompact : IsCompact (closure (range z))) (hμ : 0 < μ) (hβ : 0 ≤ β)
    (hfinite : ∀ n, F (z n) = (u n:EReal))
    (hdescent : ∀ n, μ*dist (z (n+1)) (z n)^2 ≤ u n-u (n+1))
    (hslope : ∀ n, slope (z (n+1)) ≤ ENNReal.ofReal (β*dist (z (n+1)) (z n)))
    (hvalue : Tendsto u atTop (𝓝 ℓ))
    (hcluster : ∀ p, MapClusterPt p atTop z → F p = (ℓ:EReal))
    (hKL : ∀ p, MapClusterPt p atTop z → HasKLAtEReal F slope p) :
    Summable (fun n => dist (z (n+1)) (z n)) := by
  classical
  let R : X → ℝ := fun y => if h : ∃ b : ℝ, F y = (b:EReal) then Classical.choose h else ℓ
  have hR (y : X) (b : ℝ) (hb : F y = (b:EReal)) : R y = b := by
    have hh : ∃ c : ℝ, F y = (c:EReal) := ⟨b,hb⟩
    dsimp only [R]
    rw [dite_eq_left hh]
    exact EReal.coe_injective ((Classical.choose_spec hh).symm.trans hb)
  have hfinite_of_gt (y : X) (hy : ℓ < R y) : F y = (R y:EReal) := by
    by_cases h : ∃ b : ℝ, F y = (b:EReal)
    · rw [hR y (Classical.choose h) (Classical.choose_spec h)]
      exact Classical.choose_spec h
    · simp [R,h] at hy
  have horbit (n : ℕ) : R (z n) = u n := hR (z n) (u n) (hfinite n)
  apply summable_dist_of_kl_of_compact (f := R) hcompact hμ hβ
  · simpa only [horbit] using hdescent
  · exact hslope
  · simpa only [horbit] using hvalue
  · intro p hp
    exact hR p ℓ (hcluster p hp)
  · intro p hp
    exact (hKL p hp).hasKLAt_of_finite_band (hcluster p hp) hR hfinite_of_gt


/- Uniform square-root KL control yields explicit geometric energy and step
bounds. The estimate uses the slope at the next iterate. Zero energies and a
zero relative-error constant are included, without differentiating at zero. -/
theorem geometric_bounds_of_sqrt_kl_descent
    {e d : ℕ → ℝ} {slope : ℕ → ENNReal} {μ β A : ℝ}
    (hμ : 0 < μ) (hβ : 0 ≤ β) (hA : 0 < A)
    (he : ∀ n, 0 ≤ e n) (hd : ∀ n, 0 ≤ d n)
    (hdescent : ∀ n, μ*d n^2 ≤ e n-e (n+1))
    (hslope : ∀ n, slope (n+1) ≤ ENNReal.ofReal (β*d n))
    (hKL : ∀ n, 0 < e (n+1) →
      1 ≤ ENNReal.ofReal (A/(2*Real.sqrt (e (n+1))))*slope (n+1)) :
    let r := A^2*β^2/(4*μ+A^2*β^2)
    0 ≤ r ∧ r < 1 ∧
      (∀ n, e n ≤ e 0*r^n) ∧
      ∀ n, d n ≤ Real.sqrt (e 0/μ)*(Real.sqrt r)^n := by
  let K := A^2*β^2
  let r := K/(4*μ+K)
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hden : 0 < 4*μ+K := by positivity
  have hr0 : 0 ≤ r := div_nonneg hK hden.le
  have hr1 : r < 1 := (div_lt_one hden).mpr (by linarith)
  have hstep (n : ℕ) : e (n+1) ≤ r*e n := by
    by_cases hz : e (n+1)=0
    · rw [hz]
      exact mul_nonneg hr0 (he n)
    have hp : 0 < e (n+1) := lt_of_le_of_ne (he _) (Ne.symm hz)
    have hs : 0 < Real.sqrt (e (n+1)) := Real.sqrt_pos.mpr hp
    have hrelative : 1 ≤ A/(2*Real.sqrt (e (n+1)))*(β*d n) := by
      have hh := (hKL n hp).trans (mul_le_mul_right (hslope n) _)
      rw [←ENNReal.ofReal_mul (by positivity),ENNReal.one_le_ofReal] at hh
      exact hh
    have hroot : 2*Real.sqrt (e (n+1)) ≤ A*β*d n := by
      have hh : 1 ≤ (A*β*d n)/(2*Real.sqrt (e (n+1))) := by
        convert! hrelative using 1
        ring
      have hh' := (le_div_iff₀ (by positivity : 0 < 2*Real.sqrt (e (n+1)))).mp hh
      simpa only [one_mul] using hh'
    have hsq : 4*e (n+1) ≤ K*d n^2 := by
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 2*Real.sqrt (e (n+1))) hroot 2
      rw [mul_pow,Real.sq_sqrt (he _)] at hh
      dsimp [K]
      nlinarith only [hh]
    have hmul := mul_le_mul_of_nonneg_left (hdescent n) hK
    have hcomb : (4*μ+K)*e (n+1) ≤ K*e n := by
      nlinarith [mul_le_mul_of_nonneg_left hsq hμ.le]
    dsimp [r]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hden).mpr (by nlinarith only [hcomb])
  have henergy (n : ℕ) : e n ≤ e 0*r^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        e (n+1) ≤ r*e n := hstep n
        _ ≤ r*(e 0*r^n) := mul_le_mul_of_nonneg_left ih hr0
        _ = e 0*r^(n+1) := by rw [pow_succ];ring
  refine ⟨hr0,hr1,henergy,?_⟩
  intro n
  have hb : μ*d n^2 ≤ e 0*r^n := by linarith [hdescent n,he (n+1),henergy n]
  have hsq : d n^2 ≤ (e 0/μ)*r^n := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hμ).mpr (by nlinarith only [hb])
  have hnonneg : 0 ≤ Real.sqrt (e 0/μ)*(Real.sqrt r)^n := by positivity
  apply (sq_le_sq₀ (hd n) hnonneg).mp
  convert! hsq using 1
  rw [mul_pow,Real.sq_sqrt (div_nonneg (he 0) hμ.le),←pow_mul,
    Nat.mul_comm n 2,pow_mul,Real.sq_sqrt hr0]

/- A complete metric trajectory with uniform square-root KL, sufficient descent
and relative error converges at an explicit geometric rate. No compactness or
prior convergence assumption is needed. This statement does not infer a uniform
square-root estimate from unrestricted pointwise KL data. -/
theorem tendsto_geometric_of_sqrt_kl_descent {X : Type*} [MetricSpace X] [CompleteSpace X]
    {z : ℕ → X} {e : ℕ → ℝ} {slope : ℕ → ENNReal} {μ β A : ℝ}
    (hμ : 0 < μ) (hβ : 0 ≤ β) (hA : 0 < A) (he : ∀ n, 0 ≤ e n)
    (hdescent : ∀ n, μ*dist (z (n+1)) (z n)^2 ≤ e n-e (n+1))
    (hslope : ∀ n, slope (n+1) ≤ ENNReal.ofReal (β*dist (z (n+1)) (z n)))
    (hKL : ∀ n, 0 < e (n+1) →
      1 ≤ ENNReal.ofReal (A/(2*Real.sqrt (e (n+1))))*slope (n+1)) :
    let r := A^2*β^2/(4*μ+A^2*β^2)
    0 ≤ r ∧ r < 1 ∧ (∀ n, e n ≤ e 0*r^n) ∧
      ∃ p, Tendsto z atTop (𝓝 p) ∧
        ∀ n, dist (z n) p ≤ Real.sqrt (e 0/μ)*(Real.sqrt r)^n/(1-Real.sqrt r) := by
  obtain ⟨hr0,hr1,hegeo,hdgeo⟩ := geometric_bounds_of_sqrt_kl_descent
    hμ hβ hA he (fun _ => dist_nonneg) hdescent hslope hKL
  let r := A^2*β^2/(4*μ+A^2*β^2)
  have hs : Real.sqrt r < 1 := by
    have hh := Real.sqrt_lt_sqrt hr0 hr1
    simpa only [Real.sqrt_one] using hh
  have hb (n : ℕ) : dist (z n) (z (n+1)) ≤ Real.sqrt (e 0/μ)*(Real.sqrt r)^n := by
    simpa only [dist_comm] using hdgeo n
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (Real.sqrt r) (Real.sqrt (e 0/μ)) hs hb)
  exact ⟨hr0,hr1,hegeo,p,hp,dist_le_of_le_geometric_of_tendsto (Real.sqrt r) (Real.sqrt (e 0/μ)) hs hb hp⟩

/- A square-root KL estimate valid only after `N` gives quantitative bounds
from the energy at `N`. The finite prefix need satisfy no descent condition. -/
theorem tendsto_geometric_of_sqrt_kl_descent_tail {X : Type*}
    [MetricSpace X] [CompleteSpace X]
    {z : ℕ → X} {e : ℕ → ℝ} {slope : ℕ → ENNReal} {μ β A : ℝ} (N : ℕ)
    (hμ : 0 < μ) (hβ : 0 ≤ β) (hA : 0 < A)
    (he : ∀ n, N ≤ n → 0 ≤ e n)
    (hdescent : ∀ n, N ≤ n → μ*dist (z (n+1)) (z n)^2 ≤ e n-e (n+1))
    (hslope : ∀ n, N ≤ n →
      slope (n+1) ≤ ENNReal.ofReal (β*dist (z (n+1)) (z n)))
    (hKL : ∀ n, N ≤ n → 0 < e (n+1) →
      1 ≤ ENNReal.ofReal (A/(2*Real.sqrt (e (n+1))))*slope (n+1)) :
    let r := A^2*β^2/(4*μ+A^2*β^2)
    0 ≤ r ∧ r < 1 ∧ (∀ n, e (N+n) ≤ e N*r^n) ∧
      ∃ p, Tendsto z atTop (𝓝 p) ∧
        ∀ n, dist (z (N+n)) p ≤
          Real.sqrt (e N/μ)*(Real.sqrt r)^n/(1-Real.sqrt r) := by
  obtain ⟨hr0,hr1,henergy,p,hp,hdist⟩ := tendsto_geometric_of_sqrt_kl_descent
    (z := fun n => z (n+N)) (e := fun n => e (n+N))
    (slope := fun n => slope (n+N)) hμ hβ hA
    (fun n => he (n+N) (by omega))
    (fun n => by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using hdescent (n+N) (by omega))
    (fun n => by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using hslope (n+N) (by omega))
    (fun n hn => by
      have hk := hKL (n+N) (by omega) (by
        simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hn)
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hk)
  exact ⟨hr0,hr1,fun n => by simpa only [Nat.zero_add,Nat.add_comm] using! henergy n,
    p,(tendsto_add_atTop_iff_nat N).mp hp,
    fun n => by simpa only [Nat.zero_add,Nat.add_comm] using! hdist n⟩

/- Local square-root KL estimates at all cluster points give a geometric tail
for a compact trajectory, at a common finite objective level. Compactness
provides completeness on the orbit closure, so the ambient space need not be
complete. Neither a uniform coefficient nor primal convergence is assumed. -/
theorem tendsto_geometric_of_local_sqrt_kl_ereal_of_compact
    {X : Type*} [MetricSpace X] {z : ℕ → X} {F : X → EReal}
    {slope : X → ENNReal} {u : ℕ → ℝ} {μ β ℓ : ℝ}
    (hcompact : IsCompact (closure (range z))) (hμ : 0 < μ) (hβ : 0 ≤ β)
    (hfinite : ∀ n, F (z n)=(u n:EReal))
    (hdescent : ∀ n, μ*dist (z (n+1)) (z n)^2 ≤ u n-u (n+1))
    (hslope : ∀ n, slope (z (n+1)) ≤ ENNReal.ofReal (β*dist (z (n+1)) (z n)))
    (hvalue : Tendsto u atTop (𝓝 ℓ))
    (hcluster : ∀ p, MapClusterPt p atTop z → F p=(ℓ:EReal))
    (hKL : ∀ p, MapClusterPt p atTop z → ∃ A > 0, ∃ η > 0, ∃ U ∈ 𝓝 p,
      ∀ y ∈ U, ∀ b : ℝ, F y=(b:EReal) → ℓ < b → b < ℓ+η →
        1 ≤ ENNReal.ofReal (A/(2*Real.sqrt (b-ℓ)))*slope y) :
    ∃ A > 0, ∃ N : ℕ,
      let r := A^2*β^2/(4*μ+A^2*β^2)
      0 ≤ r ∧ r < 1 ∧ (∀ n, u (N+n)-ℓ ≤ (u N-ℓ)*r^n) ∧
        ∃ p, Tendsto z atTop (𝓝 p) ∧ F p=(ℓ:EReal) ∧
          ∀ n, dist (z (N+n)) p ≤
            Real.sqrt ((u N-ℓ)/μ)*(Real.sqrt r)^n/(1-Real.sqrt r) := by
  let Ω := {p | MapClusterPt p atTop z}
  have hmem : ∀ᶠ n in atTop, z n ∈ closure (range z) :=
    Eventually.of_forall (fun n => subset_closure (mem_range_self n))
  have hΩ : IsCompact Ω := hcompact.of_isClosed_subset isClosed_setOfPred_clusterPt
    (fun _ hp => isClosed_closure.mem_of_mapClusterPt hp hmem)
  obtain ⟨ε,hε,η,hη,A,hA,hunif⟩ := hΩ.exists_uniform_sqrt_kl_inequality_ereal
    (fun p hp => hcluster p hp) (fun p hp => hKL p hp)
  have hnear : ∀ᶠ n in atTop, z n ∈ Metric.thickening ε Ω :=
    (hcompact.tendsto_nhdsSet_of_mapClusterPt hmem (fun _ _ hx => hx)).eventually
      (Metric.thickening_mem_nhdsSet Ω hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hnear.and
    (hvalue.eventually_lt_const (by linarith : ℓ < ℓ+η)))
  have hmono : Antitone u := antitone_nat_of_succ_le (fun n => by
    have hh := hdescent n
    have hn := mul_nonneg hμ.le (sq_nonneg (dist (z (n+1)) (z n)))
    linarith)
  have hge (n : ℕ) : ℓ ≤ u n := hmono.le_of_tendsto hvalue n
  let S := closure (range z)
  let : CompleteSpace S := hcompact.isComplete.completeSpace_coe
  let w : ℕ → S := fun n => ⟨z n,subset_closure (mem_range_self n)⟩
  obtain ⟨hr0,hr1,he,p,hp,hd⟩ := tendsto_geometric_of_sqrt_kl_descent_tail
    (z := w) (e := fun n => u n-ℓ) (slope := fun n => slope (z n)) N hμ hβ hA
    (fun n _ => sub_nonneg.mpr (hge n))
    (fun n _ => by simpa only [Subtype.dist_eq,sub_sub_sub_cancel_right] using hdescent n)
    (fun n _ => hslope n)
    (fun n hn hpos => hunif (z (n+1)) (hN (n+1) (by omega)).1
      (u (n+1)) (hfinite (n+1)) (by linarith) (hN (n+1) (by omega)).2)
  have hpX : Tendsto z atTop (𝓝 (p:X)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hp
  exact ⟨A,hA,N,hr0,hr1,he,(p:X),hpX,hcluster p (ClusterPt.of_le_nhds hpX),hd⟩

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.KurdykaLojasiewicz.Limiting
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Local convergence at an attentive Kurdyka–Łojasiewicz cluster point -/

public section

open Filter
open scoped Topology BigOperators

namespace KurdykaLojasiewicz

/-- Concavity bounds a desingularizer's decrease
below by the tangent at the larger positive gap. -/
private lemma desingularizerDrop {η : EReal} {φ : ℝ → ℝ} {s t : ℝ}
    (hφ : KurdykaLojasiewicz.IsDesingularizingOn η φ)
    (hs : 0 < s) (hη : (s : EReal) < η) (ht : 0 ≤ t) (hts : t ≤ s) :
    deriv φ s * (s - t) ≤ φ s - φ t := by
  -- The secant to a smaller gap has slope at least the derivative at `s`.
  rcases hts.eq_or_lt with rfl | hts
  · rw [sub_self, mul_zero, sub_self]
  obtain ⟨_, _, _, hconc, hsmooth, _⟩ := hφ
  have hopen : IsOpen {u : ℝ | 0 < u ∧ (u : EReal) < η} :=
    isOpen_Ioi.inter (isOpen_Iio.preimage continuous_coe_real_ereal)
  have hdiff := (hsmooth.contDiffAt (hopen.mem_nhds ⟨hs, hη⟩)).differentiableAt_one
  have hlt : (t : EReal) < η := (EReal.coe_lt_coe_iff.mpr hts).trans hη
  have h := hconc.deriv_le_slope ⟨ht, hlt⟩ ⟨hs.le, hη⟩ hts hdiff
  rw [slope_def_field] at h
  exact (le_div_iff₀ (sub_pos.mpr hts)).mp h

/-- A norm bound on a limiting subgradient yields
a real KL inequality by bounding extended distance by the distance to that subgradient. -/
theorem one_le_mul_of_kl_of_mem {E : Type*} [SeminormedAddCommGroup E] {S : Set E} {v : E} {q D : ℝ}
    (hv : v ∈ S) (hq : ‖v‖ ≤ q) (hD : 0 ≤ D)
    (hKL : 1 ≤ ENNReal.ofReal D * Metric.infEDist 0 S) : 1 ≤ D * q := by
  -- Reflect the bound after replacing the infimum by an explicit finite distance.
  have hdist := Metric.infEDist_le_edist_of_mem (x := (0 : E)) hv
  rw [edist_dist, dist_comm, dist_zero_right] at hdist
  have h := hKL.trans (mul_le_mul_right (hdist.trans (ENNReal.ofReal_le_ofReal hq)) _)
  rw [← ENNReal.ofReal_mul hD, ← ENNReal.ofReal_one] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hD ((norm_nonneg _).trans hq))).mp h

/-- A lagged KL bound and a desingularized
energy drop bound twice the next step by the previous step plus a potential drop. -/
theorem two_step_length_of_kl {a b d next D drop : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hKL : 1 ≤ D * (b * d)) (hDrop : D * (a * next ^ 2) ≤ drop) :
    2 * next ≤ d + (b / a) * drop := by
  -- Multiply the descent estimate by the relative-error bound to eliminate `D`.
  have hdpos : 0 < d := by
    by_contra! h
    rw [le_antisymm h hd, mul_zero, mul_zero] at hKL
    exact (not_le_of_gt zero_lt_one) hKL
  have hsq : a * next ^ 2 ≤ (b * d) * drop := calc
    a * next ^ 2 ≤ (D * (b * d)) * (a * next ^ 2) :=
      le_mul_of_one_le_left (mul_nonneg ha.le (sq_nonneg next)) hKL
    _ = (b * d) * (D * (a * next ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hDrop (mul_nonneg hb hd)
  have hbound : next ^ 2 ≤ d * ((b / a) * drop) := calc
    next ^ 2 ≤ ((b * d) * drop) / a := (le_div_iff₀ ha).mpr
      (mul_comm a (next ^ 2) ▸ hsq)
    _ = _ := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
  -- Complete the square and cancel the strictly positive preceding step length.
  apply le_of_mul_le_mul_left _ hdpos
  nlinarith only [hbound, sq_nonneg (d - next)]

/-- If the decreasing energy reaches its lower
limit, all subsequent step lengths vanish. -/
theorem summable_of_attained_energy {e d : ℕ → ℝ} {a ℓ : ℝ} (ha : 0 < a)
    (hanti : Antitone e) (hlower : ∀ k, ℓ ≤ e k) (hHit : ∃ N, e N = ℓ)
    (hdrop : ∀ k, a * d (k + 1) ^ 2 ≤ e k - e (k + 1)) :
    Summable (fun k ↦ d (k + 1)) := by
  -- The energy is constant past `N`, so squared descent forces a stationary tail.
  obtain ⟨N, hN⟩ := hHit
  have hEq j (hj : N ≤ j) : e j = ℓ := le_antisymm ((hanti hj).trans_eq hN) (hlower j)
  apply (summable_nat_add_iff (f := fun k ↦ d (k + 1)) N).mp
  have hzero k : d (k + N + 1) = 0 := by
    have hk := Nat.le_add_left N k
    have h := hdrop (k + N)
    rw [hEq _ hk, hEq _ (hk.trans (Nat.le_succ _)), sub_self] at h
    by_contra hd
    exact (not_lt_of_ge h) (mul_pos ha (sq_pos_of_ne_zero hd))
  simp only [hzero, summable_zero]

/-- Starting sufficiently close to a cluster point
with small remaining budget, local budget descent traps the whole tail and bounds its length. -/
private lemma summableFromLocalBudget {E : Type*} [PseudoMetricSpace E] {w : ℕ → E} {p : E}
    {d B : ℕ → ℝ} {r : ℝ} {N : ℕ} (hd : ∀ k, 0 ≤ d k)
    (hstep : ∀ k, dist (w k) (w (k + 1)) = d (k + 1))
    (hstart : dist (w N) p + B N < r) (hB : ∀ j ≥ N, 0 ≤ B j)
    (hdrop : ∀ j ≥ N, dist (w j) p < r → d (j + 1) + B (j + 1) ≤ B j) :
    Summable (fun k ↦ d (k + 1)) := by
  let S : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range k, d (i + N + 1)
  -- Distance from the start is bounded by the partial length.
  have hdist k : dist (w (k + N)) p ≤ dist (w N) p + S k := by
    have h := dist_le_range_sum_dist (fun j ↦ w (j + N)) k
    simp only [zero_add, Nat.add_right_comm _ 1 N, hstep] at h
    have hreverse : dist (w (k + N)) (w N) ≤ S k := (dist_comm _ _).le.trans h
    have hsum : dist (w (k + N)) (w N) + dist (w N) p ≤ dist (w N) p + S k := by
      linarith only [hreverse]
    exact (dist_triangle _ (w N) _).trans hsum
  -- Preserve the sum of the length spent and the budget left at the endpoint.
  have hbudget k : S k + B (k + N) ≤ B N := by
    induction k with
    | zero => simp only [S, Finset.range_zero, Finset.sum_empty, zero_add, le_refl]
    | succ k ih =>
      have hk : N ≤ k + N := Nat.le_add_left N k
      have hball : dist (w (k + N)) p < r := by
        linarith only [hdist k, ih, hB _ hk, hstart]
      dsimp only [S] at ih ⊢
      rw [Finset.sum_range_succ, Nat.succ_add, Nat.succ_eq_add_one]
      linarith only [ih, hdrop _ hk hball]
  -- Nonnegative endpoint budgets leave a uniform bound on every partial length.
  refine (summable_nat_add_iff (f := fun k ↦ d (k + 1)) N).mp ?_
  refine summable_of_sum_range_le (c := B N) (fun k ↦ hd (k + N + 1)) fun k ↦ ?_
  exact (le_add_of_nonneg_right (hB _ (Nat.le_add_left N k))).trans (hbudget k)

/-- With positive decreasing gaps, a local KL
inequality yields finite length by trapping the tail near a value-attentive cluster point. -/
private lemma summablePositiveKLGaps {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → EReal} {p : E} {w v : ℕ → E} {e d : ℕ → ℝ} {a b ℓ : ℝ}
    {indices : ℕ → ℕ} (hidx : StrictMono indices) (hw : Tendsto (w ∘ indices) atTop (𝓝 p))
    (ha : 0 < a) (hb : 0 ≤ b) (hd : ∀ k, 0 ≤ d k)
    (hstep : ∀ k, dist (w k) (w (k + 1)) = d (k + 1))
    (hzero : Tendsto d atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 ℓ)) (hpos : ∀ k, ℓ < e k)
    (hdrop : ∀ k, a * d (k + 1) ^ 2 ≤ e k - e (k + 1))
    (hF : ∀ k, F (w k) = (e k : EReal)) (hp : F p = (ℓ : EReal))
    (hv : ∀ k, v k ∈ Subdifferential.limiting F (w k)) (hnorm : ∀ k, ‖v k‖ ≤ b * d k)
    {φ : ℝ → ℝ} (hKL : KurdykaLojasiewicz.AtWith F p φ) : Summable (fun k ↦ d (k + 1)) := by
  -- Small positive gaps eventually lie in the KL window and have vanishing potential.
  obtain ⟨η, U, hη, hU, hφ, hineq⟩ := hKL.exists_neighborhood
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  let gap := fun k ↦ e k - ℓ
  have hgap : Tendsto gap atTop (𝓝 0) := by
    simpa only [sub_self] using he.sub_const ℓ
  have hwindow : ∀ᶠ k in atTop, (gap k : EReal) < η :=
    ((continuous_coe_real_ereal.tendsto 0).comp hgap).eventually (gt_mem_nhds hη)
  obtain ⟨K, hK⟩ := eventually_atTop.mp hwindow
  have hgpos k : 0 < gap k := sub_pos.mpr (hpos k)
  have hφzero : Tendsto (φ ∘ gap) atTop (𝓝 0) := by
    have ht : Tendsto φ (𝓝[{s : ℝ | 0 ≤ s ∧ (s : EReal) < η}] 0) (𝓝 (φ 0)) :=
      hφ.2.2.1 0 ⟨le_rfl, hη⟩
    rw [hφ.1] at ht
    exact ht.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hgap, hwindow.mono fun k hk ↦ ⟨(hgpos k).le, hk⟩⟩)
  let B := fun k ↦ d k + (b / a) * φ (gap k)
  have hb' := div_nonneg hb ha.le
  have hBzero : Tendsto B atTop (𝓝 0) := by
    simpa only [B, Function.comp_apply, mul_zero, add_zero] using
      hzero.add (hφzero.const_mul (b / a))
  have hsmall : Tendsto (fun k ↦ dist (w (indices k)) p + B (indices k)) atTop (𝓝 0) := by
    have hdist := tendsto_iff_dist_tendsto_zero.mp hw
    simpa only [Function.comp_apply, add_zero] using hdist.add (hBzero.comp hidx.tendsto_atTop)
  obtain ⟨j, hj⟩ := ((hidx.tendsto_atTop.eventually_ge_atTop K).and
    (hsmall.eventually_lt_const hr)).exists
  refine summableFromLocalBudget hd hstep hj.2 ?_ ?_
  · intro k hk
    exact add_nonneg (hd k) (mul_nonneg hb' (hφ.2.1 _ ⟨(hgpos k).le, hK _ (hj.1.trans hk)⟩))
  -- In the trapping ball, combine KL at the current point with descent to the next.
  intro k hk hball
  have hηk := hK k (hj.1.trans hk)
  have hderiv := hφ.deriv_pos (hgpos k) hηk
  have hkl := hineq (w k) (hrU hball)
  rw [hF k] at hkl
  have hlocal : 1 ≤ ENNReal.ofReal (deriv φ (gap k)) *
      Metric.infEDist 0 (Subdifferential.limiting F (w k)) := by
    dsimp only at hkl
    simp only [hp, EReal.toReal_coe] at hkl
    exact hkl (EReal.coe_ne_bot _) (EReal.coe_lt_top _) (hgpos k) hηk
  have hreal := one_le_mul_of_kl_of_mem (hv k) (hnorm k) hderiv.le hlocal
  have hle : gap (k + 1) ≤ gap k := by
    dsimp only [gap]
    linarith only [hdrop k, mul_nonneg ha.le (sq_nonneg (d (k + 1)))]
  have hscaled : deriv φ (gap k) * (a * d (k + 1) ^ 2) ≤
      φ (gap k) - φ (gap (k + 1)) := by
    have hgapdrop : e k - e (k + 1) = gap k - gap (k + 1) := by
      dsimp only [gap]
      ring
    exact (mul_le_mul_of_nonneg_left ((hdrop k).trans_eq hgapdrop) hderiv.le).trans
      (desingularizerDrop hφ (hgpos k) hηk (hgpos (k + 1)).le hle)
  dsimp only [B]
  linarith only [two_step_length_of_kl ha (hd k) hb hreal hscaled]

/-- Sufficient decrease, a lagged relative error,
and KL at a value-attentive cluster point imply finite length and convergence to that point. -/
theorem finite_length_of_attentive_cluster {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → EReal} {p : E} {w v : ℕ → E}
    {e d : ℕ → ℝ} {a b ℓ : ℝ} {indices : ℕ → ℕ}
    (hidx : StrictMono indices) (hw : Tendsto (w ∘ indices) atTop (𝓝 p))
    (ha : 0 < a) (hb : 0 ≤ b) (hd : ∀ k, 0 ≤ d k)
    (hstep : ∀ k, dist (w k) (w (k + 1)) = d (k + 1))
    (hzero : Tendsto d atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 ℓ)) (hlower : ∀ k, ℓ ≤ e k)
    (hdrop : ∀ k, a * d (k + 1) ^ 2 ≤ e k - e (k + 1))
    (hF : ∀ k, F (w k) = (e k : EReal)) (hp : F p = (ℓ : EReal))
    (hv : ∀ k, v k ∈ Subdifferential.limiting F (w k)) (hnorm : ∀ k, ‖v k‖ ≤ b * d k)
    {φ : ℝ → ℝ} (hKL : KurdykaLojasiewicz.AtWith F p φ) :
    Summable (fun k ↦ d (k + 1)) ∧ Tendsto w atTop (𝓝 p) := by
  -- Separate a stationary tail from a tail with strictly positive KL gaps.
  have hlength : Summable (fun k ↦ d (k + 1)) := by
    by_cases h : ∃ N, e N = ℓ
    · have hanti := antitone_nat_of_succ_le fun k ↦
        sub_nonneg.mp ((mul_nonneg ha.le (sq_nonneg _)).trans (hdrop k))
      exact summable_of_attained_energy ha hanti hlower h hdrop
    · have hpos k := lt_of_le_of_ne (hlower k) fun hk ↦ h ⟨k, hk.symm⟩
      exact summablePositiveKLGaps hidx hw ha hb hd hstep hzero he hpos hdrop hF hp hv hnorm hKL
  -- Finite length gives a Cauchy limit, which must be the chosen cluster point.
  have hdistLength : Summable (fun k ↦ dist (w k) (w (k + 1))) := by
    simpa only [hstep] using hlength
  obtain ⟨limit, hlimit⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdistLength)
  have heq := tendsto_nhds_unique (hlimit.comp hidx.tendsto_atTop) hw
  exact ⟨hlength, heq ▸ hlimit⟩

end KurdykaLojasiewicz

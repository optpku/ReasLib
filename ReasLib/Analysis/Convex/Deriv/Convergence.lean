/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Deriv
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Convergence of derivatives of convex functions

Pointwise convergence of convex functions on a real neighborhood implies
convergence of their derivatives at its center when the limit and the
approximants are differentiable there. For a sequence of differentiable
convex functions on an open interval with differentiable convex limit,
the derivatives converge uniformly on each compact subinterval. The
uniform convergence uses monotonicity of the approximating derivatives
and continuity of the limiting derivative.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 25.
-/

public section

open Filter Set
open scoped Topology

/-- Pointwise convergence to a differentiable limit on a real neighbourhood forces the
derivatives of differentiable convex approximants to converge at its centre. -/
theorem tendsto_deriv_of_convexOn_of_tendsto {ι : Type*} {L : Filter ι}
    {I : Set ℝ} {f : ℝ → ℝ} {u : ι → ℝ → ℝ} {x : ℝ} (hI : I ∈ 𝓝 x)
    (hf : DifferentiableAt ℝ f x) (hc : ∀ i, ConvexOn ℝ I (u i))
    (hd : ∀ i, DifferentiableAt ℝ (u i) x)
    (hu : ∀ y ∈ I, Tendsto (fun i => u i y) L (𝓝 (f y))) :
    Tendsto (fun i => deriv (u i) x) L (𝓝 (deriv f x)) := by
  have hx := mem_of_mem_nhds hI
  have hs (y : ℝ) (hy : y ∈ I) :
      Tendsto (fun i => slope (u i) x y) L (𝓝 (slope f x y)) := by
    simpa only [slope_def_field] using ((hu y hy).sub (hu x hx)).div_const (y - x)
  obtain ⟨hl, hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hf.hasDerivAt
  apply tendsto_order.2
  constructor
  · intro a ha
    have hmem : ∀ᶠ y in 𝓝[<] x, y ∈ I := mem_nhdsWithin_of_mem_nhds hI
    have hside : ∀ᶠ y in 𝓝[<] x, y < x := self_mem_nhdsWithin
    have hy : ∀ᶠ y in 𝓝[<] x, y ∈ I ∧ y < x ∧ a < slope f x y :=
      hmem.and (hside.and ((tendsto_order.1 hl).1 a ha))
    obtain ⟨y, hyI, hyx, hay⟩ := hy.exists
    filter_upwards [(tendsto_order.1 (hs y hyI)).1 a hay] with i hi
    rw [slope_comm (u i) x y] at hi
    exact hi.trans_le ((hc i).slope_le_deriv hyI hx hyx (hd i))
  · intro b hb
    have hmem : ∀ᶠ y in 𝓝[>] x, y ∈ I := mem_nhdsWithin_of_mem_nhds hI
    have hside : ∀ᶠ y in 𝓝[>] x, x < y := self_mem_nhdsWithin
    have hy : ∀ᶠ y in 𝓝[>] x, y ∈ I ∧ x < y ∧ slope f x y < b :=
      hmem.and (hside.and ((tendsto_order.1 hr).2 b hb))
    obtain ⟨y, hyI, hxy, hyb⟩ := hy.exists
    filter_upwards [(tendsto_order.1 (hs y hyI)).2 b hyb] with i hi
    exact ((hc i).deriv_le_slope hx hyI hxy (hd i)).trans_lt hi

/-- Pointwise convergence on a finite set gives simultaneous control of the absolute errors. -/
theorem Finset.eventually_abs_sub_lt_of_tendsto
    {ι α : Type*} {L : Filter ι} {u : ι → α → ℝ} {f : α → ℝ} {s : Finset α}
    {ε : ℝ} (hε : 0 < ε) (hu : ∀ x ∈ s, Tendsto (fun i => u i x) L (𝓝 (f x))) :
    ∀ᶠ i in L, ∀ x ∈ s, |u i x - f x| < ε := by
  apply (s.eventually_all).2
  intro x hx
  simpa only [Real.dist_eq] using (Metric.tendsto_nhds.1 (hu x hx) ε hε)

/-- Monotonicity in the spatial variable upgrades pointwise convergence to a continuous
limit to uniform convergence on each closed bounded real interval. -/
theorem tendstoUniformlyOn_Icc_of_monotoneOn_of_tendsto
    {gSeq : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmonoSeq : ∀ i : ℕ, MonotoneOn (gSeq i) (Set.Icc a b))
    (hgcont : ContinuousOn g (Set.Icc a b))
    (hpointwise :
      ∀ x ∈ Set.Icc a b,
        Filter.Tendsto (fun i : ℕ => gSeq i x) Filter.atTop (nhds (g x))) :
    TendstoUniformlyOn gSeq g Filter.atTop (Set.Icc a b) := by
  let K : Set ℝ := Set.Icc a b
  have hKcompact : IsCompact K := isCompact_Icc
  have huc : UniformContinuousOn g K := hKcompact.uniformContinuousOn_of_continuous hgcont
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  -- First choose a spatial scale on which the limit function oscillates by less than `ε / 3`.
  have hεthirdpos : 0 < ε / 3 := by
    positivity
  rcases (Metric.uniformContinuousOn_iff.mp huc) (ε / 3) hεthirdpos with ⟨δ, hδpos, hδ⟩
  have hδhalf_pos : 0 < δ / 2 := by
    positivity
  rcases hKcompact.elim_nhds_subcover (fun x => Metric.ball x (δ / 2)) (by
      intro x hx
      exact Metric.ball_mem_nhds x hδhalf_pos) with ⟨t, htK, hcover⟩
  let L : ℝ → ℝ := fun y => max a (y - δ / 2)
  let R : ℝ → ℝ := fun y => min b (y + δ / 2)
  have hLmem : ∀ y ∈ t, L y ∈ K := by
    intro y hy
    have hyK : y ∈ K := htK y hy
    have hδhalf_nonneg : 0 ≤ δ / 2 := by
      positivity
    constructor
    · exact le_max_left _ _
    · refine max_le_iff.2 ?_
      constructor
      · exact hab
      · have hsub : y - δ / 2 ≤ y := by
          linarith
        exact hsub.trans hyK.2
  have hRmem : ∀ y ∈ t, R y ∈ K := by
    intro y hy
    have hyK : y ∈ K := htK y hy
    have hδhalf_nonneg : 0 ≤ δ / 2 := by
      positivity
    constructor
    · refine le_min_iff.2 ?_
      constructor
      · exact hab
      · have hadd : y ≤ y + δ / 2 := by
          linarith
        exact hyK.1.trans hadd
    · exact min_le_left _ _
  let sPts : Finset ℝ := t.image L ∪ t.image R
  have hsMem : ∀ z ∈ sPts, z ∈ K := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzL | hzR
    · rcases Finset.mem_image.mp hzL with ⟨y, hyt, rfl⟩
      exact hLmem y hyt
    · rcases Finset.mem_image.mp hzR with ⟨y, hyt, rfl⟩
      exact hRmem y hyt
  have hendpointEventually :
      ∀ᶠ n : ℕ in Filter.atTop, ∀ z ∈ sPts, |gSeq n z - g z| < ε / 3 :=
    -- Only finitely many clipped endpoints appear, so the new finite-set helper applies.
    Finset.eventually_abs_sub_lt_of_tendsto hεthirdpos (fun z hz =>
      hpointwise z (hsMem z hz))
  filter_upwards [hendpointEventually] with n hn x hx
  have hxK : x ∈ K := by
    simpa [K] using hx
  have hxCover : ∃ y ∈ t, x ∈ Metric.ball y (δ / 2) := by
    simpa [K, Set.mem_iUnion] using hcover hxK
  rcases hxCover with ⟨y, hyt, hxy⟩
  have hyK : y ∈ K := htK y hyt
  have hxyAbs : |x - y| < δ / 2 := by
    simpa [Real.dist_eq] using hxy
  have hxyLeft : y - δ / 2 < x := by
    have hAbsLeft := (abs_lt.mp hxyAbs).1
    linarith
  have hxyRight : x < y + δ / 2 := by
    have hAbsRight := (abs_lt.mp hxyAbs).2
    linarith
  have hLx : L y ≤ x := by
    -- The left endpoint of the covering interval lies to the left of `x`.
    refine max_le_iff.2 ?_
    constructor
    · exact hxK.1
    · exact hxyLeft.le
  have hxR : x ≤ R y := by
    -- The right endpoint of the covering interval lies to the right of `x`.
    refine le_min_iff.2 ?_
    constructor
    · exact hxK.2
    · exact hxyRight.le
  have hdistL : dist x (L y) < δ := by
    -- Both `x` and the clipped left endpoint stay within one `δ`-window.
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hLx)]
    have hLy : y - δ / 2 ≤ L y := le_max_right _ _
    linarith
  have hdistR : dist x (R y) < δ := by
    -- The same estimate holds for the clipped right endpoint.
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxR)]
    have hRy : R y ≤ y + δ / 2 := min_le_right _ _
    linarith
  have hLmemY : L y ∈ K := hLmem y hyt
  have hRmemY : R y ∈ K := hRmem y hyt
  have hdistL' : dist (L y) x < δ := by
    simpa [dist_comm] using hdistL
  have hdistR' : dist (R y) x < δ := by
    simpa [dist_comm] using hdistR
  have hLg : dist (g (L y)) (g x) < ε / 3 :=
    hδ (L y) hLmemY x hxK hdistL'
  have hRg : dist (g (R y)) (g x) < ε / 3 :=
    hδ (R y) hRmemY x hxK hdistR'
  have hLyMem : L y ∈ sPts := by
    have hLyImage : L y ∈ t.image L := Finset.mem_image.mpr ⟨y, hyt, rfl⟩
    exact Finset.mem_union.mpr (Or.inl hLyImage)
  have hRyMem : R y ∈ sPts := by
    have hRyImage : R y ∈ t.image R := Finset.mem_image.mpr ⟨y, hyt, rfl⟩
    exact Finset.mem_union.mpr (Or.inr hRyImage)
  have hleftLower : g (L y) - ε / 3 < gSeq n (L y) := by
    -- The eventual endpoint control converts absolute error into a one-sided lower bound.
    have hAbsLeft := (abs_lt.mp (hn (L y) hLyMem)).1
    linarith
  have hrightUpper : gSeq n (R y) < g (R y) + ε / 3 := by
    -- The right endpoint gives the matching one-sided upper bound.
    have hAbsRight := (abs_lt.mp (hn (R y) hRyMem)).2
    linarith
  have hxLower : g x - ε < gSeq n x := by
    -- Monotonicity squeezes `gSeq n x` below from the left endpoint, while continuity of `g`
    -- keeps `g x` close to `g (L y)`.
    have hLg' : |g (L y) - g x| < ε / 3 := by
      simpa [Real.dist_eq] using hLg
    have hLgLower := (abs_lt.mp hLg').1
    have hLgToLeft : g x - ε / 3 < g (L y) := by
      linarith
    have hLowerAtL : g x - 2 * ε / 3 < gSeq n (L y) := by
      linarith
    have hmono := hmonoSeq n hLmemY hxK hLx
    linarith
  have hxUpper : gSeq n x < g x + ε := by
    -- The same squeeze from the right endpoint controls the upper error.
    have hRg' : |g (R y) - g x| < ε / 3 := by
      simpa [Real.dist_eq] using hRg
    have hRgUpper := (abs_lt.mp hRg').2
    have hRgToRight : g (R y) < g x + ε / 3 := by
      linarith
    have hUpperAtR : gSeq n (R y) < g x + 2 * ε / 3 := by
      linarith
    have hmono := hmonoSeq n hxK hRmemY hxR
    linarith
  have habs : |gSeq n x - g x| < ε := by
    refine abs_lt.mpr ?_
    constructor <;> linarith
  simpa [Real.dist_eq, abs_sub_comm] using habs

/-- Derivatives of pointwise convergent differentiable convex functions converge pointwise
on the open domain and uniformly on its compact subintervals. -/
theorem ConvexOn.tendsto_deriv_uniformlyOn_Icc
    {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f) {u : ℕ → ℝ → ℝ}
    (hI : IsOpen I) (hd : DifferentiableOn ℝ f I)
    (hc : ∀ i, ConvexOn ℝ I (u i)) (hu' : ∀ i, DifferentiableOn ℝ (u i) I)
    (hu : ∀ x ∈ I, Tendsto (fun i => u i x) atTop (𝓝 (f x))) :
    (∀ x ∈ I, Tendsto (fun i => deriv (u i) x) atTop (𝓝 (deriv f x))) ∧
      ∀ ⦃a b : ℝ⦄, a ≤ b → Icc a b ⊆ I →
        TendstoUniformlyOn (fun i x => deriv (u i) x) (deriv f) atTop (Icc a b) := by
  have hpoint x (hx : x ∈ I) := tendsto_deriv_of_convexOn_of_tendsto (hI.mem_nhds hx)
    ((hd x hx).differentiableAt (hI.mem_nhds hx)) hc
    (fun i => (hu' i x hx).differentiableAt (hI.mem_nhds hx)) hu
  refine ⟨hpoint, ?_⟩
  intro a b hab habI
  exact tendstoUniformlyOn_Icc_of_monotoneOn_of_tendsto hab
    (fun i => ((hc i).monotoneOn_deriv fun x hx =>
      (hu' i x hx).differentiableAt (hI.mem_nhds hx)).mono habI)
    ((hf.continuousOn_deriv_of_isOpen hI hd).mono habI)
    (fun x hx => hpoint x (habI hx))

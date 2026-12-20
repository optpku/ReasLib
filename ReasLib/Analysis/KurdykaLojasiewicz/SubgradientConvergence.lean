/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.UniformSpace.Cauchy
public import ReasLib.Optimization.Algorithms.Descent.SufficientDecrease
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.InnerProduct.RelativeError
public import ReasLib.Analysis.KurdykaLojasiewicz.Limiting
public import ReasLib.Logic.Function.Trajectory
import ReasLib.Analysis.Series.SummationByParts

/-!
# Convergence of subgradient descent trajectories

For a proper, lower semicontinuous and bounded-below Kurdyka–Łojasiewicz
objective, a bounded Euclidean trajectory is Cauchy if it satisfies
sufficient decrease and subgradient relative error and every cluster
point is critical at the infimum of the trajectory's objective values.

The proof uses one desingularizer near the common cluster level. Its
concavity converts the slope inequality and the decrease estimate into
summability of the successive distances.
-/

public section

open Filter
open scoped Topology

namespace KurdykaLojasiewicz

/-- An admissible desingularizer is nonnegative
on its nonnegative level window. -/
private lemma IsDesingularizingOn.nonneg {η : EReal} {φ : ℝ → ℝ}
    (hφ : IsDesingularizingOn η φ) {s : ℝ} (hs : 0 ≤ s) (hsη : (s : EReal) < η) : 0 ≤ φ s := by
  -- The two endpoint bounds place `s` in the admissibility window.
  exact hφ.2.1 s ⟨hs, hsη⟩

/-- A bounded-below sequence of finite `WithTop ℝ`
values has bounded-below real representatives. -/
private lemma realValuesOfFinite {f : ℕ → WithTop ℝ} (hf : ∀ k, f k < ⊤)
    (hBelow : BddBelow (Set.range f)) :
    ∃ u : ℕ → ℝ, (∀ k, f k = (u k : WithTop ℝ)) ∧ BddBelow (Set.range u) := by
  -- Choose real representatives, then lift the lower-bound comparison back to ℝ.
  classical
  choose u hu using fun k ↦ WithTop.ne_top_iff_exists.mp (hf k).ne
  obtain ⟨bound, hbound⟩ := hBelow
  have hboundTop : bound < ⊤ := (hbound (Set.mem_range_self 0)).trans_lt (hf 0)
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp hboundTop.ne
  refine ⟨u, fun k ↦ (hu k).symm, c, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact WithTop.coe_le_coe.mp (hc.trans_le ((hbound (Set.mem_range_self k)).trans_eq (hu k).symm))

/-- The tangent at the larger positive gap bounds
the drop of a concave desingularizer from below. -/
private lemma derivMulLeDesingularizerDrop {η : EReal} {φ : ℝ → ℝ}
    (hφ : IsDesingularizingOn η φ) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    (hs : 0 < s) (hsη : (s : EReal) < η) : deriv φ s * (s - t) ≤ φ s - φ t := by
  obtain hlt | rfl := hts.lt_or_eq
  · -- A smaller real cutoff provides an open interval on which φ is differentiable.
    obtain ⟨r, hsr, hrη⟩ := EReal.exists_between_coe_real hsη
    have hmem : s ∈ Set.Ioo (0 : ℝ) r := ⟨hs, EReal.coe_lt_coe_iff.mp hsr⟩
    have hsub : Set.Ioo (0 : ℝ) r ⊆ {x : ℝ | 0 < x ∧ (x : EReal) < η} :=
      fun _ hx ↦ ⟨hx.1, (EReal.coe_lt_coe_iff.mpr hx.2).trans hrη⟩
    have hd := ((hφ.2.2.2.2.1.mono hsub).contDiffAt (isOpen_Ioo.mem_nhds hmem)).differentiableAt_one
    have htη := (EReal.coe_le_coe_iff.mpr hts).trans_lt hsη
    -- Apply concavity at the right endpoint and clear the positive denominator.
    have hslope := hφ.2.2.2.1.deriv_le_slope ⟨ht, htη⟩ ⟨hs.le, hsη⟩ hlt hd
    rw [slope_def_field] at hslope
    exact (le_div_iff₀ (sub_pos.mpr hlt)).mp hslope
  · simp only [sub_self, mul_zero, le_refl]

/-- A real upper bound on the distance to a member
of `S` can replace the extended distance to `S` in a product lower bound. -/
private lemma oneLeMulOfInfEDist {X : Type*} [PseudoMetricSpace X]
    {x y : X} {S : Set X} {A B : ℝ} (hy : y ∈ S) (hB : dist x y ≤ B) (hA : 0 ≤ A)
    (h : 1 ≤ ENNReal.ofReal A * Metric.infEDist x S) : 1 ≤ A * B := by
  -- Bound the infimum by the witness before converting the product to ℝ.
  have hle : Metric.infEDist x S ≤ ENNReal.ofReal B := calc
    Metric.infEDist x S ≤ edist x y := Metric.infEDist_le_edist_of_mem hy
    _ = ENNReal.ofReal (dist x y) := edist_dist _ _
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hB
  have hmul := h.trans (mul_le_mul_right hle (ENNReal.ofReal A))
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_one] at hmul
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA (dist_nonneg.trans hB))).mp hmul

/-- Sufficient decrease, the KL product bound, and
the concavity drop bound control twice the next step length. -/
private lemma twoMulStepLePreviousAddDrop {a b A p q G Δ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hA : 0 ≤ A) (hp : 0 ≤ p) (hq : 0 ≤ q) (hKL : 1 ≤ A * (b * p))
    (hDecrease : a * q ^ 2 ≤ G) (hDrop : A * G ≤ Δ) : 2 * q ≤ p + (b / a) * Δ := by
  -- Combine the bounds without dividing by either step length.
  have hsq : a * q ^ 2 ≤ (b * p) * Δ := calc
    a * q ^ 2 = 1 * (a * q ^ 2) := (one_mul _).symm
    _ ≤ (A * (b * p)) * (a * q ^ 2) :=
      mul_le_mul_of_nonneg_right hKL (mul_nonneg ha.le (sq_nonneg q))
    _ = (b * p) * (A * (a * q ^ 2)) := by ring
    _ ≤ (b * p) * Δ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hDecrease hA).trans hDrop) (mul_nonneg hb hp)
  have hΔ : 0 ≤ Δ := (mul_nonneg hA ((mul_nonneg ha.le (sq_nonneg q)).trans hDecrease)).trans hDrop
  let c := (b / a) * Δ
  have hc : 0 ≤ c := mul_nonneg (div_nonneg hb ha.le) hΔ
  have hqc : q ^ 2 ≤ p * c := by
    refine (mul_le_mul_iff_right₀ ha).mp ?_
    calc
      a * q ^ 2 ≤ (b * p) * Δ := hsq
      _ = p * ((b / a) * a) * Δ := by
        rw [div_mul_cancel₀ _ ha.ne']
        ring
      _ = a * (p * c) := by
        dsimp only [c]
        ring
  -- The arithmetic mean of `p` and `c` bounds their geometric mean.
  exact two_mul_le_add_of_sq_le_mul hp hc hqc

/-- Consecutive distances are summable if they are
paid for by drops of a nonnegative potential. -/
private lemma summableDistOfPotentialDrop {X : Type*} [PseudoMetricSpace X]
    (u : ℕ → X) (V : ℕ → ℝ) (hV : ∀ n, 0 ≤ V n)
    (hDrop : ∀ n, dist (u n) (u (n + 1)) ≤ V n - V (n + 1)) :
    Summable (fun n ↦ dist (u n) (u (n + 1))) := by
  exact Real.summable_of_nonneg_of_le_sub hV (fun _ ↦ dist_nonneg) hDrop

/-- A sequence eventually in a compact set has a
nonempty compact cluster set and tends to its neighborhood filter. -/
private lemma compactClusterSet {X : Type*} [TopologicalSpace X] [R1Space X]
    {z : ℕ → X} {K : Set X}
    (hK : IsCompact K) (hmem : ∀ᶠ k in atTop, z k ∈ K) :
    let Ω := {x | MapClusterPt x atTop z}
    Ω.Nonempty ∧ IsCompact Ω ∧ Tendsto z atTop (𝓝ˢ Ω) := by
  -- A cluster point in K supplies nonemptiness; closedness gives compactness of the cluster set.
  intro Ω
  obtain ⟨x, _, hx⟩ := hK.exists_mapClusterPt_of_frequently hmem.frequently
  have hclosed : IsClosed Ω := isClosed_setOfPred_clusterPt (f := Filter.map z Filter.atTop)
  have hΩ : Ω ⊆ closure K :=
    fun _ hy ↦ (hy : MapClusterPt _ atTop z).mem_closure_of_mem K (mem_map.mpr hmem)
  refine ⟨⟨x, hx⟩, hK.closure.of_isClosed_subset hclosed hΩ, ?_⟩
  exact hK.tendsto_nhdsSet_of_mapClusterPt hmem fun _ _ hy ↦ hy

/-- A bounded trajectory in positive-dimensional Euclidean space is Cauchy for a proper,
lower semicontinuous, bounded-below Kurdyka–Łojasiewicz objective if the trajectory has
sufficient decrease and subgradient relative error, and every cluster point is critical
with objective value equal to the infimum of the trajectory's objective values. -/
theorem cauchySeq_of_descent {N : ℕ} (hN : 0 < N)
    (objective : EuclideanSpace ℝ (Fin N) → WithTop ℝ)
    (hProper : WithTop.IsProper objective) (hLsc : LowerSemicontinuous objective)
    (hLowerBound : BddBelow (Set.range objective))
    (step : EuclideanSpace ℝ (Fin N) → Set (EuclideanSpace ℝ (Fin N)))
    (z : ℕ → EuclideanSpace ℝ (Fin N)) (hRun : Function.IsTrajectory step z)
    (hBounded : Bornology.IsBounded (Set.range z))
    (hDecrease : Function.HasSufficientDecrease objective z)
    (hError : Function.HasSubgradientRelativeError objective z)
    (hCritical : ∀ point, MapClusterPt point Filter.atTop z →
      0 ∈ Subdifferential.limitingOnDomain objective point)
    (hLevel : ∀ point, MapClusterPt point Filter.atTop z →
      objective point = sInf (Set.range (objective ∘ z)))
    (hKL : KurdykaLojasiewicz.IsKL objective) : CauchySeq z := by
  -- Normalize the finite objective values and fix the descent and error coefficients.
  obtain ⟨b, hb, w, hw⟩ := hError
  have hwMem (k : ℕ) := Subdifferential.mem_limitingOnDomain_iff.mp (hw k).1
  have hBelow : BddBelow (Set.range (objective ∘ z)) :=
    hLowerBound.mono (Set.range_comp_subset_range _ _)
  obtain ⟨u, hu, huBelow⟩ := realValuesOfFinite (fun k ↦ (hwMem k).1) hBelow
  obtain ⟨a, ha, hDescent⟩ := (Function.hasSufficientDecrease_iff_sub objective z u hu).mp hDecrease
  let d (k : ℕ) := ‖z (k + 1) - z k‖
  have hd (k : ℕ) : 0 ≤ d k := norm_nonneg _
  have huAnti : Antitone u := antitone_nat_of_succ_le fun k ↦
    sub_nonneg.mp ((mul_nonneg ha.le (sq_nonneg (d k))).trans (hDescent k))
  let ell := ⨅ k, u k
  let g (k : ℕ) := u k - ell
  have hg (k : ℕ) : 0 ≤ g k := sub_nonneg.mpr (ciInf_le huBelow k)
  have hgAnti : Antitone g := fun _ _ h ↦ sub_le_sub_right (huAnti h) _
  -- If the limiting value is attained, descent makes the tail constant.
  by_cases hZero : ∃ k, g k = 0
  · obtain ⟨j, hj⟩ := hZero
    have hFlat (k : ℕ) (hk : j ≤ k) : u k = ell :=
      sub_eq_zero.mp ((le_trans (hgAnti hk) hj.le).antisymm (hg k))
    have hStep (k : ℕ) (hk : j ≤ k) : z (k + 1) = z k := by
      have hle := hDescent k
      rw [hFlat k hk, hFlat (k + 1) (hk.trans (Nat.le_succ k)), sub_self] at hle
      have hsq := nonpos_of_mul_nonpos_right hle ha
      exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero (hsq.antisymm (sq_nonneg _))))
    have hTail : (fun n ↦ z (n + j)) = fun _ ↦ z j := by
      funext n
      induction n with
      | zero => rw [Nat.zero_add]
      | succ n ih =>
        rw [Nat.succ_add, hStep (n + j) (Nat.le_add_left j n), ih]
    apply (cauchySeq_shift j).mp
    rw [hTail]
    exact cauchySeq_const (z j)
  -- Otherwise use compactness to apply the uniform KL inequality near the cluster set.
  have hgPos (k : ℕ) : 0 < g k := (hg k).lt_of_ne (Ne.symm fun hk ↦ hZero ⟨k, hk⟩)
  have hInf : sInf (Set.range (objective ∘ z)) = (ell : WithTop ℝ) := by
    rw [sInf_range, WithTop.coe_iInf huBelow]
    exact congrArg iInf (funext hu)
  let Ω := {x | MapClusterPt x atTop z}
  have hInClosure : ∀ᶠ k in atTop, z k ∈ closure (Set.range z) :=
    Eventually.of_forall fun k ↦ subset_closure (Set.mem_range_self k)
  obtain ⟨⟨x, hx⟩, hCompact, hTendsto⟩ := compactClusterSet hBounded.isCompact_closure hInClosure
  have hConst (p) (hp : p ∈ Ω) (q) (hq : q ∈ Ω) : objective p = objective q :=
    (hLevel p hp).trans (hLevel q hq).symm
  have hKLΩ (p) (hp : p ∈ Ω) :
      (Subdifferential.limiting (WithBot.some ∘ objective) p).Nonempty ∧
        (objective p = ⊤ ∨ At objective p) :=
    ⟨⟨0, (Subdifferential.mem_limitingOnDomain_iff.mp (hCritical p hp)).2⟩,
      Or.inr (hKL p ⟨0, hCritical p hp⟩)⟩
  let f : EuclideanSpace ℝ (Fin N) → EReal := WithBot.some ∘ objective
  obtain ⟨ε, η, φ, hε, hη, hφ, hKLUniform⟩ := uniformize hProper hLsc hCompact hConst hKLΩ
  have hfx : f x = (ell : EReal) := congrArg WithBot.some ((hLevel x hx).trans hInf)
  have hfz (k : ℕ) : f (z k) = (u k : EReal) := congrArg WithBot.some (hu k)
  -- On one common tail, the gaps and the distances to the cluster set lie in the KL window.
  obtain ⟨r, hr, hrη⟩ := EReal.exists_between_coe_real hη
  have huLim : Tendsto u atTop (𝓝 ell) := tendsto_atTop_ciInf huAnti huBelow
  have hgLim : Tendsto g atTop (𝓝 0) := by
    simpa only [sub_self] using huLim.sub_const ell
  have hSmall : ∀ᶠ k in atTop, g k < r := hgLim.eventually_lt_const (EReal.coe_pos.mp hr)
  have hNear : ∀ᶠ k in atTop, z k ∈ Metric.thickening ε Ω :=
    hTendsto (Metric.thickening_mem_nhdsSet Ω hε)
  obtain ⟨j, hj⟩ := eventually_atTop.mp (hNear.and hSmall)
  have hgUpper (k : ℕ) (hk : j ≤ k) : (g k : EReal) < η :=
    (EReal.coe_lt_coe_iff.mpr (hj k hk).2).trans hrη
  have hKLReal (k : ℕ) (hk : j ≤ k + 1) : 1 ≤ deriv φ (g (k + 1)) * (b * d k) := by
    have hLower : f x < f (z (k + 1)) := by
      rw [hfx, hfz, EReal.coe_lt_coe_iff]
      exact sub_pos.mp (hgPos (k + 1))
    have hUpper : f (z (k + 1)) < f x + η := by
      rw [hfx, hfz]
      have hsum : ell + g (k + 1) = u (k + 1) := add_sub_cancel _ _
      rw [← hsum, EReal.coe_add]
      exact EReal.add_lt_add_left_coe (hgUpper (k + 1) hk) ell
    have hkl : 1 ≤ ENNReal.ofReal (deriv φ ((f (z (k + 1))).toReal - (f x).toReal)) *
        Metric.infEDist 0 (Subdifferential.limiting f (z (k + 1))) := hKLUniform x hx (z (k + 1))
      (Metric.mem_thickening_iff_infEDist_lt.mp (hj (k + 1) hk).1) hLower hUpper
    rw [hfx, hfz, EReal.toReal_coe, EReal.toReal_coe] at hkl
    have hdist : dist 0 (w (k + 1)) ≤ b * d k := by
      simpa only [dist_zero_left] using (hw k).2
    exact oneLeMulOfInfEDist (hwMem (k + 1)).2 hdist
      (hφ.deriv_pos (hgPos (k + 1)) (hgUpper (k + 1) hk)).le hkl
  -- Telescoping the scalar recurrence bounds the length of the shifted trajectory.
  let V (k : ℕ) := d k + (b / a) * φ (g (k + 1))
  have hPotential (k : ℕ) (hk : j ≤ k + 1) : 0 ≤ V k :=
    add_nonneg (hd k) (mul_nonneg (div_nonneg hb.le ha.le) (hφ.nonneg (hg _) (hgUpper _ hk)))
  have hDrop (k : ℕ) (hk : j ≤ k + 1) : d (k + 1) ≤ V k - V (k + 1) := by
    have hGap : g (k + 1) - g (k + 1 + 1) = u (k + 1) - u (k + 1 + 1) :=
      sub_sub_sub_cancel_right _ _ _
    have hDecreaseGap : a * d (k + 1) ^ 2 ≤ g (k + 1) - g (k + 1 + 1) :=
      hGap ▸ hDescent (k + 1)
    have hTangent := derivMulLeDesingularizerDrop hφ (hg _) (hgAnti (Nat.le_succ (k + 1)))
      (hgPos _) (hgUpper _ hk)
    have hRec := twoMulStepLePreviousAddDrop ha hb.le (hφ.deriv_pos (hgPos _) (hgUpper _ hk)).le
      (hd k) (hd (k + 1)) (hKLReal k hk) hDecreaseGap hTangent
    dsimp only [V]
    linarith only [hRec]
  refine (cauchySeq_shift (j + 1)).mp (cauchySeq_of_summable_dist ?_)
  refine summableDistOfPotentialDrop (fun n ↦ z (n + (j + 1))) (fun n ↦ V (n + j))
    (fun n ↦ hPotential _ ((Nat.le_add_left j n).trans (Nat.le_succ _))) fun n ↦ ?_
  simpa only [d, dist_eq_norm_sub', ← Nat.add_assoc, Nat.add_right_comm] using
    hDrop (n + j) ((Nat.le_add_left j n).trans (Nat.le_succ _))

end KurdykaLojasiewicz

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Bornology.Basic
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.RecessionFunction.Sublevel
public import ReasLib.Order.Minimizer
import ReasLib.Analysis.Convex.RecessionCone.Bounded
import ReasLib.Analysis.Convex.Sublevel
import ReasLib.Topology.Semicontinuity.EReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimizing sequences for extended-real functions

A minimizing sequence stays in the effective domain and its function values
converge to the infimum of the range. If a real sublevel set at a threshold
strictly above this infimum is bounded, the sequence has bounded range because
its tail lies in the sublevel set and its initial segment is finite.

For a closed proper convex function on a real coordinate space, a trivial recession
cone implies boundedness of sequences whose values approach the infimum, and every
cluster point is a minimizer. When the minimizer is unique, the sequence converges
to it.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory
  in Hilbert Spaces*, Chapters 1 and 11, for the definition and the bounded-sublevel argument.
-/

@[expose] public section

open Filter

universe u

namespace ERealFunction

variable {X : Type u}

/-- A sequence minimizes an extended-real-valued function when it stays in the effective domain
and its function values converge to the infimum of the function's range. -/
def IsMinimizingSequence (f : X → EReal) (x : ℕ → X) : Prop :=
  (∀ n : ℕ, x n ∈ effective_domain f) ∧
    Tendsto (f ∘ x) atTop (nhds (sInf (Set.range f)))

/-- Every term of a minimizing sequence belongs to the function's effective domain. -/
theorem IsMinimizingSequence.mem_dom {f : X → EReal} {x : ℕ → X}
    (hx : IsMinimizingSequence f x) (n : ℕ) :
    x n ∈ effective_domain f :=
  hx.1 n

/-- Every value along a minimizing sequence is strictly below positive infinity. -/
theorem IsMinimizingSequence.lt_top {f : X → EReal} {x : ℕ → X}
    (hx : IsMinimizingSequence f x) (n : ℕ) :
    f (x n) < ⊤ := by
  simpa [mem_effective_domain] using hx.mem_dom n

/-- The values of a minimizing sequence converge to the infimum of the function's range. -/
theorem IsMinimizingSequence.tendsto {f : X → EReal} {x : ℕ → X}
    (hx : IsMinimizingSequence f x) :
    Tendsto (f ∘ x) atTop (nhds (sInf (Set.range f))) :=
  hx.2

/-- A sequence is minimizing exactly when its values are strictly below `+∞` and converge to the
infimum of the function's range. Values equal to `−∞` are allowed. -/
theorem isMinimizingSequence_iff_lt_top (f : X → EReal) (x : ℕ → X) :
    IsMinimizingSequence f x ↔
      (∀ n : ℕ, f (x n) < ⊤) ∧
        Tendsto (f ∘ x) atTop (nhds (sInf (Set.range f))) := by
  simp [IsMinimizingSequence, mem_effective_domain]

/-- A minimizing sequence has bounded range if the real sublevel set at some threshold strictly
above the infimum of the function's range is bounded. The sequence is eventually in that
sublevel set, and its finite initial segment is bounded. -/
theorem IsMinimizingSequence.isBounded_range_of_bounded_realSublevelSet [Bornology X]
    {f : X → EReal} {x : ℕ → X} (hx : IsMinimizingSequence f x) {ξ : ℝ}
    (hξ : sInf (Set.range f) < (ξ : EReal))
    (hbounded : Bornology.IsBounded (realSublevelSet f ξ)) :
    Bornology.IsBounded (Set.range x) := by
  have htail : ∀ᶠ n in atTop, x n ∈ realSublevelSet f ξ := by
    have hle : ∀ᶠ n in atTop, f (x n) ≤ (ξ : EReal) :=
      hx.tendsto.eventually (Iic_mem_nhds hξ)
    simpa only [mem_realSublevelSet] using hle
  rcases eventually_atTop.mp htail with ⟨N, hN⟩
  let s₀ : Set X := x '' {n : ℕ | n < N}
  have hs₀_finite : s₀.Finite := (Set.finite_lt_nat N).image x
  have hrange_subset : Set.range x ⊆ s₀ ∪ realSublevelSet f ξ := by
    rintro y ⟨n, rfl⟩
    by_cases hn : n < N
    · exact Or.inl ⟨n, hn, rfl⟩
    · exact Or.inr (hN n (Nat.le_of_not_lt hn))
  exact (hs₀_finite.isBounded.union hbounded).subset hrange_subset

private theorem eventually_exists_near_minimizer {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (xSeq : ℕ → (Fin n → ℝ))
    (hInfFinite : (⨅ x, f x) ≠ ⊤ ∧ (⨅ x, f x) ≠ ⊥)
    (hnearby :
      ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ x : Fin n → ℝ,
            f x ≤ (⨅ x, f x) + (δ : EReal) →
              ∃ z : Fin n → ℝ, z ∈ unconstrained_problem_solutions f ∧ ‖z - x‖ < ε)
    (hnearMin :
      Filter.Tendsto (fun i : ℕ => f (xSeq i)) Filter.atTop (nhds (⨅ x, f x))) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i : ℕ in Filter.atTop,
        ∃ z : Fin n → ℝ, z ∈ unconstrained_problem_solutions f ∧ ‖z - xSeq i‖ < ε := by
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := hnearby ε hε
  have hInf_coe :
      ((((⨅ x, f x)).toReal : ℝ) : EReal) = (⨅ x, f x) := by
    simpa using (EReal.coe_toReal (x := (⨅ x, f x)) hInfFinite.1 hInfFinite.2)
  -- Move from convergence to `inf f` to eventual membership in the strict sublevel `inf f + δ`.
  have hlt :
      (⨅ x, f x) < (⨅ x, f x) + (δ : EReal) := by
    have hltReal :
        ((⨅ x, f x)).toReal < ((⨅ x, f x)).toReal + δ := by
      linarith
    have hltE :
        (((((⨅ x, f x)).toReal : ℝ) : EReal)) <
          (((((⨅ x, f x)).toReal + δ : ℝ) : EReal)) := by
      exact EReal.coe_lt_coe_iff.2 hltReal
    simpa [hInf_coe, add_assoc, add_left_comm, add_comm] using hltE
  have hEventuallyLt :
      ∀ᶠ i : ℕ in Filter.atTop, f (xSeq i) < (⨅ x, f x) + (δ : EReal) := by
    simpa using hnearMin (Iio_mem_nhds hlt)
  -- On that tail, the quantitative estimate gives a nearby minimizer.
  filter_upwards [hEventuallyLt] with i hi
  exact hδ (xSeq i) (le_of_lt hi)

private theorem bounded_range_of_eventually_unit_close {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (xSeq : ℕ → (Fin n → ℝ))
    (hMinBounded : Bornology.IsBounded (unconstrained_problem_solutions f))
    (hnear :
      ∀ᶠ i : ℕ in Filter.atTop,
        ∃ z : Fin n → ℝ, z ∈ unconstrained_problem_solutions f ∧ ‖z - xSeq i‖ < 1) :
    Bornology.IsBounded (Set.range xSeq) := by
  rcases hMinBounded.exists_pos_norm_le with ⟨R, _hRpos, hR⟩
  rcases Filter.eventually_atTop.mp hnear with ⟨N, hN⟩
  have hheadFinite : (xSeq '' Set.Iic N).Finite := (Set.finite_Iic N).image xSeq
  have hheadBounded : Bornology.IsBounded (xSeq '' Set.Iic N) := hheadFinite.isBounded
  -- A point within distance `1` of a bounded minimum set lies in a fixed closed ball.
  have htailSubset : xSeq '' Set.Ici N ⊆ Metric.closedBall (0 : Fin n → ℝ) (R + 1) := by
    intro y hy
    rcases hy with ⟨i, hiN, rfl⟩
    rcases hN i hiN with ⟨z, hzMin, hzClose⟩
    have hzNorm : ‖z‖ ≤ R := hR z hzMin
    have hzClose' : ‖xSeq i - z‖ < 1 := by
      simpa [norm_sub_rev] using hzClose
    have hxNorm : ‖xSeq i‖ < R + 1 := by
      calc
        ‖xSeq i‖ = ‖(xSeq i - z) + z‖ := by simp
        _ ≤ ‖xSeq i - z‖ + ‖z‖ := norm_add_le _ _
        _ < 1 + R := add_lt_add_of_lt_of_le hzClose' hzNorm
        _ = R + 1 := by ring
    simpa [Metric.mem_closedBall, dist_eq_norm] using le_of_lt hxNorm
  have htailBounded : Bornology.IsBounded (Metric.closedBall (0 : Fin n → ℝ) (R + 1)) :=
    Metric.isBounded_closedBall
  -- Split the range into the finite head and the uniformly bounded tail.
  have hrangeSubset :
      Set.range xSeq ⊆ xSeq '' Set.Iic N ∪ Metric.closedBall (0 : Fin n → ℝ) (R + 1) := by
    intro y hy
    rcases hy with ⟨i, rfl⟩
    by_cases hiN : N ≤ i
    · exact Or.inr (htailSubset ⟨i, hiN, rfl⟩)
    · exact Or.inl ⟨i, Nat.le_of_lt (Nat.lt_of_not_ge hiN), rfl⟩
  exact (hheadBounded.union htailBounded).subset hrangeSubset

private theorem clusterPt_mem_minimizerSet_of_proximity {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (xSeq : ℕ → (Fin n → ℝ))
    (hMinClosed : IsClosed (unconstrained_problem_solutions f))
    (hnear :
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i : ℕ in Filter.atTop,
          ∃ z : Fin n → ℝ, z ∈ unconstrained_problem_solutions f ∧ ‖z - xSeq i‖ < ε) :
    ∀ x : Fin n → ℝ, MapClusterPt x Filter.atTop xSeq → x ∈ unconstrained_problem_solutions f := by
  intro x hxCluster
  -- Frequent visits near a cluster point combine with eventual proximity to the minimum set.
  have hxClosure : x ∈ closure (unconstrained_problem_solutions f) := by
    refine Metric.mem_closure_iff.2 ?_
    intro ε hε
    have hεhalf : 0 < ε / 2 := by
      linarith
    have hfreqBall :
        ∃ᶠ i : ℕ in Filter.atTop, xSeq i ∈ Metric.ball x (ε / 2) :=
      hxCluster.frequently (Metric.ball_mem_nhds x hεhalf)
    have hnearHalf :
        ∀ᶠ i : ℕ in Filter.atTop,
          ∃ z : Fin n → ℝ, z ∈ unconstrained_problem_solutions f ∧ ‖z - xSeq i‖ < ε / 2 :=
      hnear (ε / 2) hεhalf
    obtain ⟨i, hiBall, hiNear⟩ := (hfreqBall.and_eventually hnearHalf).exists
    rcases hiNear with ⟨z, hzMin, hzClose⟩
    have hDistBall : dist (xSeq i) x < ε / 2 := Metric.mem_ball.mp hiBall
    have hDistClose : dist z (xSeq i) < ε / 2 := by
      simpa [dist_eq_norm] using hzClose
    have hDistBall' : dist x (xSeq i) < ε / 2 := by
      simpa [dist_comm] using hDistBall
    have hDistClose' : dist (xSeq i) z < ε / 2 := by
      simpa [dist_comm] using hDistClose
    refine ⟨z, hzMin, ?_⟩
    calc
      dist x z ≤ dist x (xSeq i) + dist (xSeq i) z := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hDistBall' hDistClose'
      _ = ε := by ring
  simpa [hMinClosed.closure_eq] using hxClosure

/-- If a closed proper convex coordinate function has only the zero recession direction,
then a sequence whose values tend to the infimum has bounded range and every cluster point
is a global minimizer. -/
theorem bounded_range_and_clusterPt_mem_minimizers
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (hclosed : ERealFunction.ClosedConvexFunction f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hnoRecession : ∀ y ∈ recessionConeEReal f, y = 0) (xSeq : ℕ → (Fin n → ℝ))
    (hnearMin :
      Filter.Tendsto (fun i : ℕ => f (xSeq i)) Filter.atTop (nhds (⨅ x, f x))) :
    Bornology.IsBounded (Set.range xSeq) ∧
      ∀ x : Fin n → ℝ, MapClusterPt x Filter.atTop xSeq → x ∈ unconstrained_problem_solutions f := by
  classical
  have hlevel (r : ℝ) : Bornology.IsBounded (realSublevelSet f r) := by
    by_contra hb
    have hne : (realSublevelSet f r).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty] at hb
      exact hb Bornology.isBounded_empty
    have hclosedLevel : IsClosed (realSublevelSet f r) := hclosed.2.isClosed_preimage _
    have hconvLevel : Convex ℝ (realSublevelSet f r) :=
      (convexFunction_level_sets_convex hclosed.1 (r : EReal)).2
    obtain ⟨y, hy0, hy⟩ :=
      exists_nonzero_mem_recessionCone_of_unbounded hne hclosedLevel hconvLevel hb
    exact hy0 (hnoRecession y ((mem_rayRecessionCone_realSublevelSet_iff f hclosed hproper hne).1 hy))
  have hp : IsProperExtendedRealFunction f :=
    ⟨fun x => hproper.2.2 x (Set.mem_univ x),
      effectiveDomain_univ_eq_effective_domain f ▸ properConvexFunctionOn_effectiveDomain_nonempty hproper⟩
  obtain ⟨x₀, hx₀, hmin₀⟩ :=
    exists_isMinOn_univ_of_bounded_real_sublevelSets f hp hclosed.2 hlevel
  have hmin_iff (x : Fin n → ℝ) :
      x ∈ unconstrained_problem_solutions f ↔ f x = ⨅ y, f y := by
    rw [mem_unconstrained_problem_solutions_iff_forall_le]
    exact ⟨fun h => le_antisymm (le_iInf h) (iInf_le f x),
      fun h y => h.trans_le (iInf_le f y)⟩
  let m : EReal := ⨅ x, f x
  have hm : f x₀ = m := (hmin_iff x₀).1 (mem_unconstrained_problem_solutions_iff.mpr hmin₀)
  have hmFinite : m ≠ ⊤ ∧ m ≠ ⊥ := by
    rw [← hm]
    exact ⟨hx₀.ne, hp.ne_bot x₀⟩
  have hmCoe : (m.toReal : EReal) = m := EReal.coe_toReal hmFinite.1 hmFinite.2
  have hMinClosed : IsClosed (unconstrained_problem_solutions f) := by
    convert hclosed.2.isClosed_preimage m using 1
    ext x
    exact (hmin_iff x).trans ⟨fun h => h.le, fun h => le_antisymm h (iInf_le f x)⟩
  let r : ℝ := m.toReal + 1
  have hmr : m < (r : EReal) := by
    calc
      m = (m.toReal : EReal) := hmCoe.symm
      _ < (r : EReal) := EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right _ zero_lt_one)
  have hMinBounded : Bornology.IsBounded (unconstrained_problem_solutions f) :=
    (hlevel r).subset fun x hx => ((hmin_iff x).1 hx).trans_le hmr.le
  have hcompact : IsCompact (realSublevelSet f r) :=
    Metric.isCompact_of_isClosed_isBounded (hclosed.2.isClosed_preimage _) (hlevel r)
  have hnearby : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x : Fin n → ℝ, f x ≤ m + (δ : EReal) →
        ∃ z ∈ unconstrained_problem_solutions f, ‖z - x‖ < ε := by
    intro ε hε
    let B : Set (Fin n → ℝ) := {x | ∀ z ∈ unconstrained_problem_solutions f, ε ≤ ‖z - x‖}
    have hB : IsClosed B := by
      have hEq : B = ⋂ z, ⋂ (_ : z ∈ unconstrained_problem_solutions f),
          {x | ε ≤ ‖z - x‖} := by
        ext x
        simp [B]
      rw [hEq]
      exact isClosed_iInter fun z => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_const.sub continuous_id).norm
    have hcut : ∃ a : ℝ, m < (a : EReal) ∧ (a : EReal) < (r : EReal) ∧
        ∀ x ∈ realSublevelSet f r ∩ B, (a : EReal) < f x := by
      by_cases hne : (realSublevelSet f r ∩ B).Nonempty
      · obtain ⟨w, hw, hwmin⟩ :=
          (hclosed.2.lowerSemicontinuousOn _).exists_isMinOn hne (hcompact.inter_right hB)
        have hmw : m < f w := by
          apply lt_of_le_of_ne (iInf_le f w)
          intro heq
          have hw' := hw.2 w ((hmin_iff w).2 heq.symm)
          exact hε.not_ge (by simpa using hw')
        obtain ⟨a, hma, ha⟩ := EReal.exists_between_coe_real (lt_min hmr hmw)
        exact ⟨a, hma, ha.trans_le (min_le_left _ _), fun x hx =>
          (ha.trans_le (min_le_right _ _)).trans_le (isMinOn_iff.mp hwmin x hx)⟩
      · obtain ⟨a, hma, har⟩ := EReal.exists_between_coe_real hmr
        exact ⟨a, hma, har, fun x hx => (hne ⟨x, hx⟩).elim⟩
    obtain ⟨a, hma, har, ha⟩ := hcut
    have hma' : m.toReal < a := EReal.coe_lt_coe_iff.1 (hmCoe.trans_lt hma)
    refine ⟨a - m.toReal, sub_pos.mpr hma', fun x hx => ?_⟩
    have hsum : m + ((a - m.toReal : ℝ) : EReal) = (a : EReal) := by
      calc
        _ = ((m.toReal : EReal) + ((a - m.toReal : ℝ) : EReal)) :=
          congrArg (fun v : EReal => v + ((a - m.toReal : ℝ) : EReal)) hmCoe.symm
        _ = _ := by rw [← EReal.coe_add, add_comm m.toReal, sub_add_cancel]
    rw [hsum] at hx
    by_contra hfar
    have hxB : x ∈ B := fun z hz => le_of_not_gt fun h => hfar ⟨z, hz, h⟩
    exact (ha x ⟨hx.trans har.le, hxB⟩).not_ge hx
  have hEventuallyNear :
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i : ℕ in Filter.atTop,
          ∃ z : Fin n → ℝ, z ∈ unconstrained_problem_solutions f ∧ ‖z - xSeq i‖ < ε :=
    eventually_exists_near_minimizer
      (f := f) (xSeq := xSeq) hmFinite hnearby hnearMin
  -- First, specialize the eventual proximity estimate at radius `1` to bound the whole range.
  have hBounded : Bornology.IsBounded (Set.range xSeq) :=
    bounded_range_of_eventually_unit_close
      (f := f) (xSeq := xSeq) hMinBounded (hEventuallyNear 1 (by norm_num))
  refine ⟨hBounded, ?_⟩
  -- Then every cluster point lies in the closure of the minimum set, hence in the closed set.
  exact
    clusterPt_mem_minimizerSet_of_proximity
      (f := f) (xSeq := xSeq) hMinClosed hEventuallyNear

private theorem recession_eq_zero_of_singleton_minimizers
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (_hclosed : ERealFunction.ClosedConvexFunction f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (x : Fin n → ℝ) (hmin : unconstrained_problem_solutions f = ({x} : Set (Fin n → ℝ))) :
    ∀ y ∈ recessionConeEReal f, y = 0 := by
  intro y hy
  have hxmem : x ∈ unconstrained_problem_solutions f := by simp [hmin]
  have hxle := mem_unconstrained_problem_solutions_iff_forall_le.mp hxmem
  obtain ⟨z, hz⟩ := properConvexFunctionOn_effectiveDomain_nonempty hproper
  have hz' : z ∈ effective_domain f :=
    effectiveDomain_univ_eq_effective_domain f ▸ hz
  have hx : x ∈ effective_domain f := (hxle z).trans_lt hz'
  have hstep := (recessionConeEReal_step f hy hx).1
  have hxy : x + y ∈ unconstrained_problem_solutions f :=
    mem_unconstrained_problem_solutions_iff_forall_le.mpr fun w => hstep.trans (hxle w)
  rw [hmin, Set.mem_singleton_iff] at hxy
  exact add_left_cancel (hxy.trans (add_zero x).symm)

private theorem clusterPt_eq_of_singleton_minimizers {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (x : Fin n → ℝ)
    (hmin : unconstrained_problem_solutions f = ({x} : Set (Fin n → ℝ)))
    (xSeq : ℕ → (Fin n → ℝ))
    (hclusterInMin :
      ∀ y : Fin n → ℝ, MapClusterPt y Filter.atTop xSeq → y ∈ unconstrained_problem_solutions f) :
    ∀ y : Fin n → ℝ, MapClusterPt y Filter.atTop xSeq → y = x := by
  intro y hy
  -- Rewrite cluster-point membership in the minimum set using the singleton hypothesis.
  have hyMin : y ∈ unconstrained_problem_solutions f := hclusterInMin y hy
  rw [hmin] at hyMin
  simpa using hyMin

private theorem eventually_mem_closedBall_of_bounded_range {n : ℕ}
    (xSeq : ℕ → (Fin n → ℝ))
    (hBounded : Bornology.IsBounded (Set.range xSeq)) :
    ∃ R : ℝ, 0 < R ∧
      ∀ᶠ i : ℕ in Filter.atTop, xSeq i ∈ Metric.closedBall (0 : Fin n → ℝ) R := by
  rcases hBounded.exists_pos_norm_le with ⟨R, hRpos, hR⟩
  refine ⟨R, hRpos, ?_⟩
  -- The uniform norm bound places every sequence term in the same closed ball.
  refine Filter.Eventually.of_forall ?_
  intro i
  simpa [Metric.mem_closedBall, dist_eq_norm] using hR (xSeq i) ⟨i, rfl⟩

/-- For a closed proper convex coordinate function with the unique global minimizer `x`,
every sequence whose values converge to the infimum converges to `x`. -/
theorem tendsto_of_tendsto_iInf_of_unique_minimizer
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (hclosed : ERealFunction.ClosedConvexFunction f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (x : Fin n → ℝ) (hmin : unconstrained_problem_solutions f = ({x} : Set (Fin n → ℝ)))
    (xSeq : ℕ → (Fin n → ℝ))
    (hnearMin :
      Filter.Tendsto (fun i : ℕ => f (xSeq i)) Filter.atTop (nhds (⨅ x, f x))) :
    Filter.Tendsto xSeq Filter.atTop (nhds x) := by
  -- First, the singleton minimum-set hypothesis rules out recession directions.
  have hnoRecession :
      ∀ y ∈ recessionConeEReal f, y = 0 :=
    recession_eq_zero_of_singleton_minimizers
      (f := f) hclosed hproper x hmin
  -- The value convergence gives boundedness of the sequence and forces every cluster point
  -- to lie in the minimum set.
  rcases
      bounded_range_and_clusterPt_mem_minimizers
        (f := f) hclosed hproper hnoRecession xSeq hnearMin with
    ⟨hBounded, hclusterInMin⟩
  have hUniqueCluster :
      ∀ y : Fin n → ℝ, MapClusterPt y Filter.atTop xSeq → y = x :=
    clusterPt_eq_of_singleton_minimizers
      (f := f) (x := x) hmin xSeq hclusterInMin
  -- Finally, boundedness puts the sequence in a compact closed ball, and uniqueness of cluster
  -- points upgrades compactness to actual convergence.
  rcases eventually_mem_closedBall_of_bounded_range
      (xSeq := xSeq) hBounded with ⟨R, _hRpos, hEventuallyBall⟩
  refine
    (isCompact_closedBall (0 : Fin n → ℝ) R).tendsto_nhds_of_unique_mapClusterPt
      hEventuallyBall ?_
  intro y _hyBall hyCluster
  exact hUniqueCluster y hyCluster

end ERealFunction

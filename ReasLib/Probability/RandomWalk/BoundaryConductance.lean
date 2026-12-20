/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Escape
public import ReasLib.Probability.Process.Markov.Matrix
public import ReasLib.Probability.RandomWalk.DirichletPrinciple
import ReasLib.MeasureTheory.Integral.Indicator
import ReasLib.Probability.Kernel.MatrixAction
import ReasLib.Probability.Process.Markov.FutureLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conductance to a collapsed boundary

Collapsing a target set to one sink replaces the edges between an outside vertex and
the target by their total conductance. A cofinite target gives a finite network in
which the voltage with boundary values zero at the start and one at the sink is
given by a first-hit probability.

The effective conductance of this network equals the outgoing conductance at the
start times the probability of hitting the target before returning to the start.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory

noncomputable section

universe u v w

namespace ProbabilityTheory

variable {E : Type u}

/-- Collapse a target set to one sink, retaining the vertices outside it. Edges to and from the
sink sum the original weights to and from the target, and the sink loop has weight zero. -/
@[expose] def collapseConductance {E : Type u} (C : E → E → ℝ≥0∞) (A : Set E) :
    ({y : E // y ∉ A} ⊕ Unit) → ({y : E // y ∉ A} ⊕ Unit) → ℝ≥0∞ :=
  fun u v ↦
    match u, v with
    | Sum.inl x, Sum.inl y => C x.1 y.1
    | Sum.inl x, Sum.inr _ => ∑' y : E, @ite ℝ≥0∞ (y ∈ A) (Classical.propDecidable (y ∈ A)) (C x.1 y) 0
    | Sum.inr _, Sum.inl y => ∑' x : E, @ite ℝ≥0∞ (x ∈ A) (Classical.propDecidable (x ∈ A)) (C x y.1) 0
    | Sum.inr _, Sum.inr _ => 0

/-- Between two visible vertices, collapse retains the original weight. -/
@[simp] theorem collapseConductance_inl_inl (C : E → E → ℝ≥0∞)
    (A : Set E) (x y : {z : E // z ∉ A}) :
    collapseConductance C A (Sum.inl x) (Sum.inl y) = C x.1 y.1 :=
  rfl

/-- The weight from a visible vertex to the sink sums its outgoing weights to the target. -/
@[simp] theorem collapseConductance_inl_inr (C : E → E → ℝ≥0∞)
    (A : Set E) (x : {z : E // z ∉ A}) (sink : Unit) :
    collapseConductance C A (Sum.inl x) (Sum.inr sink) =
      ∑' y : E, @ite ℝ≥0∞ (y ∈ A) (Classical.propDecidable (y ∈ A)) (C x.1 y) 0 :=
  rfl

/-- The weight from the sink to a visible vertex sums its incoming weights from the target. -/
@[simp] theorem collapseConductance_inr_inl (C : E → E → ℝ≥0∞)
    (A : Set E) (sink : Unit) (y : {z : E // z ∉ A}) :
    collapseConductance C A (Sum.inr sink) (Sum.inl y) =
      ∑' x : E, @ite ℝ≥0∞ (x ∈ A) (Classical.propDecidable (x ∈ A)) (C x y.1) 0 :=
  rfl

/-- The loop at the collapsed sink has zero weight. -/
@[simp] theorem collapseConductance_inr_inr (C : E → E → ℝ≥0∞)
    (A : Set E) (i j : Unit) :
    collapseConductance C A (Sum.inr i) (Sum.inr j) = 0 :=
  rfl

/-- The collapsed conductance is symmetric whenever the original weights are symmetric. -/
theorem collapseConductance_symmetric
    {C : E → E → ℝ≥0∞} (A : Set E)
    (hSymm : ∀ x y, C x y = C y x) :
    ∀ u v : ({y : E // y ∉ A} ⊕ Unit),
      collapseConductance C A u v = collapseConductance C A v u := by
  classical
  -- Proof comment: the explicit complement-complement edge keeps ambient symmetry, and each
  -- complement-sink edge is defined by the same collapsed sum in either direction.
  intro u v
  rcases u with x | x <;> rcases v with y | y
  · simpa [collapseConductance] using
      (hSymm x.1 y.1)
  · unfold collapseConductance
    refine tsum_congr fun z ↦ ?_
    by_cases hz : z ∈ A
    · simpa [hz] using (hSymm x.1 z)
    · simp [hz]
  · unfold collapseConductance
    refine tsum_congr fun z ↦ ?_
    by_cases hz : z ∈ A
    · simpa [hz] using (hSymm z y.1)
    · simp [hz]
  · simp [collapseConductance]

/-- Collapsing a target set preserves pointwise order of the original weights. -/
theorem collapseConductance_mono
    {C C' : E → E → ℝ≥0∞} (A : Set E)
    (hCC' : ∀ x y : E, C' x y ≤ C x y) :
    ∀ u v : ({y : E // y ∉ A} ⊕ Unit),
      collapseConductance C' A u v ≤ collapseConductance C A u v := by
  classical
  -- Proof comment: every branch is either the original pointwise inequality on `C' ≤ C` or a
  -- `tsum` of such inequalities over the collapsed sink term.
  intro u v
  rcases u with x | x <;> rcases v with y | y
  · simpa [collapseConductance] using hCC' x.1 y.1
  · unfold collapseConductance
    exact ENNReal.tsum_le_tsum fun z ↦ by
      by_cases hz : z ∈ A
      · simpa [hz] using hCC' x.1 z
      · simp [hz]
  · unfold collapseConductance
    exact ENNReal.tsum_le_tsum fun z ↦ by
      by_cases hz : z ∈ A
      · simpa [hz] using hCC' z y.1
      · simp [hz]
  · simp [collapseConductance]

/-- The collapsed edge from a complement vertex into the sink is bounded
by the ambient total conductance at that same vertex. -/
private theorem cofiniteTargetCollapse_left_sink_le_conductance
    {C : E → E → ℝ≥0∞} (A : Set E) (x : {y : E // y ∉ A}) :
    collapseConductance C A (Sum.inl x) (Sum.inr ()) ≤ conductance C x.1 := by
  classical
  -- Proof comment: the sink edge is the sum of the ambient edges from `x` into `A`, so it is
  -- bounded by the full ambient row sum at `x`.
  unfold collapseConductance conductance
  refine ENNReal.tsum_le_tsum fun y ↦ ?_
  by_cases hy : y ∈ A
  · simpa [hy]
  · simp [hy]

/-- For symmetric weights with finite outgoing conductances, collapsing a cofinite target
produces finite outgoing conductances at every vertex. -/
theorem collapseConductance_conductance_lt_top
    {C : E → E → ℝ≥0∞} {A : Set E} (hAfinite : Aᶜ.Finite)
    (hSymm : ∀ x y, C x y = C y x) (hFinite : ∀ x, conductance C x < ∞) :
    ∀ u : ({y : E // y ∉ A} ⊕ Unit), conductance (collapseConductance C A) u < ∞ := by
  classical
  -- Local instance justification (proof-local temporary data): The finite network argument needs an enumeration available only from the finite complement witness.
  letI : Fintype {y : E // y ∉ A} := hAfinite.fintype
  intro u
  rcases u with x | u
  · -- Proof comment: the visible row is a finite sum of ambient edges together with one sink
    -- edge, and each summand is bounded by the ambient row sum at `x`.
    simp only [conductance, tsum_fintype, ENNReal.sum_lt_top, Finset.mem_univ, forall_true_left]
    intro a
    rcases a with y | y
    · exact
        lt_of_le_of_lt
          (by
            simpa [collapseConductance, conductance] using
              (ENNReal.le_tsum y.1 : C x.1 y.1 ≤ ∑' z : E, C x.1 z))
          (hFinite x.1)
    · exact
        lt_of_le_of_lt
          (cofiniteTargetCollapse_left_sink_le_conductance
            (C := C) A x)
          (hFinite x.1)
  · -- Proof comment: every sink-to-visible edge is the symmetric copy of a visible-to-sink edge,
    -- and there is no sink loop.
    simp only [conductance, collapseConductance, tsum_fintype, ENNReal.sum_lt_top,
      Finset.mem_univ, forall_true_left]
    intro a
    rcases a with y | y
    · exact
        lt_of_le_of_lt
          (by
            calc
              collapseConductance C A (Sum.inr ()) (Sum.inl y)
                  = collapseConductance C A (Sum.inl y) (Sum.inr ()) := by
                      simpa using
                        (collapseConductance_symmetric A hSymm
                          (Sum.inr ()) (Sum.inl y))
              _ ≤ conductance C y.1 :=
                  cofiniteTargetCollapse_left_sink_le_conductance
                    (C := C) A y)
          (hFinite y.1)
    · simp [collapseConductance]

/-- Collapsing the cofinite target into one sink preserves the total
conductance of every visible row. -/
theorem collapseConductance_conductance_inl
    {C : E → E → ℝ≥0∞} {A : Set E} [Fintype {y : E // y ∉ A}]
    (y : {z : E // z ∉ A}) :
    conductance (collapseConductance C A) (Sum.inl y) = conductance C y.1 := by
  classical
  have hvisible :
      ∑ z : {z : E // z ∉ A}, C y.1 z.1 =
        ∑' z : E, Set.indicator {z : E | z ∉ A} (fun z ↦ C y.1 z) z := by
    calc
      ∑ z : {z : E // z ∉ A}, C y.1 z.1 = ∑' z : {z : E // z ∉ A}, C y.1 z.1 := by
            symm
            exact tsum_fintype (f := fun z : {z : E // z ∉ A} ↦ C y.1 z.1)
      _ = ∑' z : E, Set.indicator {z : E | z ∉ A} (fun z ↦ C y.1 z) z := by
            exact (tsum_subtype (s := {z : E | z ∉ A}) (f := fun z : E ↦ C y.1 z))
  -- Proof comment: the visible part contributes the row sum over `Aᶜ`, while the sink collects
  -- exactly the complementary row sum over `A`.
  calc
    conductance (collapseConductance C A) (Sum.inl y)
        = (∑ z : {z : E // z ∉ A}, C y.1 z.1) +
            ∑' z : E, if z ∈ A then C y.1 z else 0 := by
              rw [conductance, tsum_fintype, Fintype.sum_sum_type]
              simp [collapseConductance]
    _ =
        (∑' z : E, Set.indicator {z : E | z ∉ A} (fun z ↦ C y.1 z) z) +
          ∑' z : E, if z ∈ A then C y.1 z else 0 := by
            rw [hvisible]
    _ =
        ∑' z : E,
          (Set.indicator {z : E | z ∉ A} (fun z ↦ C y.1 z) z +
            if z ∈ A then C y.1 z else 0) := by
              rw [← ENNReal.tsum_add]
    _ = ∑' z : E, C y.1 z := by
          refine tsum_congr fun z ↦ ?_
          by_cases hz : z ∈ A
          · simp [Set.indicator, hz]
          · simp [Set.indicator, hz]
    _ = conductance C y.1 := by
          rfl

variable [MeasurableSpace E] [DiscreteMeasurableSpace E]
variable {Ω : Type v} [MeasurableSpace Ω]

/-- A weighted row identity for `u` at `x` forces the Ohm-law current
to have zero net flow there. -/
private theorem netFlowAt_electricalCurrent_eq_zero_of_weightedSum
    {F : Type*} [Fintype F] {C : F → F → ℝ≥0∞} {u : F → ℝ} {x : F}
    (hCfinite : conductance C x < ∞)
    (hweighted :
      (conductance C x).toReal * u x = ∑ y : F, (C x y).toReal * u y) :
    netFlowAt (electricalCurrent C u) x = 0 := by
  classical
  have hentry_ne_top : ∀ y : F, C x y ≠ ∞ := by
    intro y
    have hxy_le : C x y ≤ conductance C x := by
      simpa [conductance] using (ENNReal.le_tsum y : C x y ≤ ∑' z : F, C x z)
    exact ne_of_lt (lt_of_le_of_lt hxy_le hCfinite)
  have hconductance_sum :
      ∑ y : F, (C x y).toReal = (conductance C x).toReal := by
    -- Proof comment: finiteness of the row lets us move `ENNReal.toReal` through the finite sum.
    simpa [conductance] using
      (ENNReal.toReal_sum (s := Finset.univ) (f := fun y : F ↦ C x y)
        (fun y _ ↦ hentry_ne_top y)).symm
  -- Proof comment: expand the Ohm-law row at `x`, collect the `u x` terms, and substitute the
  -- weighted row identity.
  calc
    netFlowAt (electricalCurrent C u) x
        = ∑ y : F, (C x y).toReal * (u x - u y) := by
            simp [netFlowAt, electricalCurrent]
    _ = (∑ y : F, (C x y).toReal * u x) - ∑ y : F, (C x y).toReal * u y := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          ring
    _ = ((∑ y : F, (C x y).toReal) * u x) - ∑ y : F, (C x y).toReal * u y := by
          rw [Finset.sum_mul]
    _ = (conductance C x).toReal * u x - ∑ y : F, (C x y).toReal * u y := by
          rw [hconductance_sum]
    _ = 0 := by
          linarith

/-- Once the visible vertices satisfy the weighted row identities,
the collapsed voltage is an electrical potential outside the two-point boundary
`{x, sink}`. -/
private theorem cofiniteTargetCollapse_isElectricalPotential_of_weightedSum
    {p : E → E → ℝ≥0∞} {C : E → E → ℝ≥0∞}
    [IsRandomWalkWithWeights p C]
    (x : E) {A : Set E} [Fintype {y : E // y ∉ A}]
    (hAfinite : Aᶜ.Finite) (hxA : x ∉ A)
    {u : ({y : E // y ∉ A} ⊕ Unit) → ℝ}
    (hweighted :
      ∀ y : {z : E // z ∉ A}, y.1 ≠ x →
        (conductance (collapseConductance C A) (Sum.inl y)).toReal * u (Sum.inl y) =
          ∑ z : ({z : E // z ∉ A} ⊕ Unit),
            (collapseConductance C A (Sum.inl y) z).toReal * u z) :
    IsElectricalPotential (collapseConductance C A)
      ({Sum.inl ⟨x, hxA⟩, Sum.inr ()} : Set ({y : E // y ∉ A} ⊕ Unit)) u := by
  classical
  refine ⟨?_, ?_⟩
  · intro a b
    -- Proof comment: symmetry of the collapsed conductance makes the induced Ohm-law current
    -- antisymmetric.
    rw [electricalCurrent_apply, electricalCurrent_apply,
      collapseConductance_symmetric A
          (inferInstance : IsRandomWalkWithWeights p (C)).symmetric a b]
    ring
  · intro a ha
    rcases a with y | u0
    · have hyx : y.1 ≠ x := by
        intro hyx
        have hy_sub : y = ⟨x, hxA⟩ := by
          apply Subtype.ext
          simpa using hyx
        apply ha
        simpa [hy_sub]
      -- Proof comment: every visible interior row is closed by the weighted identity supplied in
      -- `hweighted`.
      exact
        netFlowAt_electricalCurrent_eq_zero_of_weightedSum
          (C := collapseConductance C A) (u := u) (x := Sum.inl y)
          (collapseConductance_conductance_lt_top hAfinite
          (inferInstance : IsRandomWalkWithWeights p (C)).symmetric
          (inferInstance : IsRandomWalkWithWeights p (C)).conductance_lt_top (Sum.inl y))
          (hweighted y hyx)
    · cases u0
      exfalso
      exact ha (by simp)

/-- The collapsed boundary-hit event records that the first hit of
`insert x A` lands in `A`, which is the sink side of the collapsed network. -/
private def collapsedBoundaryHitEvent
    (X : ℕ → Ω → E) (x : E) (A : Set E) : Set Ω :=
  {ω | hittingAfter X (insert x A) 0 ω < ⊤ ∧
      stoppedValue X (hittingAfter X (insert x A) 0) ω ∈ A}

/-- The path kernel pushes each starting law forward along the realized trajectory.
The discrete state space makes this assignment measurable. -/
private def realizationPathKernel
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E} :
    Kernel E (ℕ → E) where
  toFun := fun z ↦ (P z : Measure Ω).map (fun ω : Ω ↦ fun n : ℕ ↦ X n ω)
  measurable' := Measurable.of_discrete

/-- Each row of the path kernel is the pushforward of `P z` along the realized trajectory. -/
@[simp] private theorem realizationPathKernel_apply
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    (z : E) :
    realizationPathKernel (P := P) (X := X) z =
      (P z : Measure Ω).map (fun ω : Ω ↦ fun n : ℕ ↦ X n ω) :=
  rfl

/-- The time-`n` marginal of the trajectory pushforward kernel is the
`n`-step transition row of the realized walk. -/
private theorem realizationPathKernel_transition
    {p : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    (x : E) (n : ℕ) :
    transitionKernel (realizationPathKernel (P := P) (X := X)) n x =
      (discreteMatrixKernel p ^ n) x := by
  classical
  let hReal :
      IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X := inferInstance
  -- Proof comment: expand the explicit path kernel and read off its time-`n` marginal from the
  -- stored realization transition law.
  rw [transitionKernel_apply]
  change
    Measure.map (fun ξ : ℕ → E ↦ ξ n)
      ((P x : Measure Ω).map (fun ω : Ω ↦ fun m : ℕ ↦ X m ω)) =
        (discreteMatrixKernel p ^ n) x
  rw [Measure.map_map]
  · simpa using! hReal.transition_eq x n
  · exact measurable_pi_apply n
  · exact measurable_pi_iff.2 fun m ↦ hReal.measurable_process m

/-- Under `P x`, the time-`0` law of the realization is concentrated at
the start state `x`. -/
private theorem initialState_prob_eq_one_local
    {p : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    (hReal : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X)
    (x : E) :
    (P x : Measure Ω) (X 0 ⁻¹' ({x} : Set E)) = 1 := by
  classical
  -- Proof comment: this is the singleton evaluation of the realization field `initial_eq`.
  have hInit := congrArg (fun ν : Measure E ↦ ν ({x} : Set E)) (hReal.initial_eq x)
  simpa [Measure.map_apply (hReal.measurable_process 0) (measurableSet_singleton x)] using hInit

/-- Under `P x`, the realized chain starts from `x` almost surely. -/
private theorem initialState_ae_eq_start_local
    {p : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    (x : E) :
    ∀ᵐ ω ∂(P x : Measure Ω), X 0 ω = x := by
  classical
  let hReal :
      IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X := inferInstance
  have hprob : (P x : Measure Ω) (X 0 ⁻¹' ({x} : Set E)) = 1 := by
    exact initialState_prob_eq_one_local (hReal := hReal) x
  have hmeas : MeasurableSet (X 0 ⁻¹' ({x} : Set E)) := by
    simpa using (hReal.measurable_process 0) (measurableSet_singleton x)
  exact (mem_ae_iff_prob_eq_one hmeas).2 hprob

/-- The trajectory pushforward gives a time-homogeneous Markov path law for the realized
matrix-kernel powers. -/
private theorem realizationPathKernel_isTimeHomogeneousMarkovProcess
    {p : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X] :
    IsTimeHomogeneousMarkovProcess X P (realizationPathKernel (P := P) (X := X)) := by
  classical
  let hReal :
      IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X := inferInstance
  refine
    { measurable_process := hReal.measurable_process
      initial_state := ?_
      path_law := ?_
      markov_property := ?_ }
  · intro z
    -- Proof comment: the `time = 0` marginal of the realization is already the Dirac mass at
    -- the starting state, so the path-kernel owner inherits the usual initial-state law.
    exact initialState_prob_eq_one_local (hReal := hReal) z
  · intro z
    -- Proof comment: by construction, each row of `realizationPathKernel` is the pushforward of
    -- `P z` along the full realized trajectory.
    exact realizationPathKernel_apply (P := P) (X := X) z
  · intro z B hB s t
    -- Proof comment: the source Markov property already gives the conditional law of `X (t + s)`;
    -- the only bridge needed here is that the induced time-`t` marginal of the path kernel is the
    -- same state kernel `(discreteMatrixKernel p ^ t)`.
    filter_upwards [hReal.markov_property z hB s t] with ω hω
    have htransition :
        ((discreteMatrixKernel p ^ t) (X s ω)).real B =
          ((transitionKernel (realizationPathKernel (P := P) (X := X)) t) (X s ω)).real B := by
      simpa using
        congrArg (fun ν : Measure E ↦ ν.real B)
          (realizationPathKernel_transition (p := p) (P := P) (X := X) (X s ω) t).symm
    exact hω.trans htransition

/-- Finite prefix avoidance of a boundary set is measurable on path
space. -/
private theorem avoidBeforePathEvent_measurable
    (B : Set E) :
    ∀ n : ℕ, MeasurableSet {ξ : ℕ → E | ∀ m < n, ξ m ∉ B}
  | 0 => by
      simp
  | n + 1 => by
      have hEq :
          {ξ : ℕ → E | ∀ m < n + 1, ξ m ∉ B} =
            {ξ : ℕ → E | ∀ m < n, ξ m ∉ B} ∩ {ξ : ℕ → E | ξ n ∉ B} := by
        ext ξ
        constructor
        · intro hξ
          refine ⟨?_, ?_⟩
          · intro m hm
            exact hξ m (Nat.lt_succ_of_lt hm)
          · exact hξ n (Nat.lt_succ_self n)
        · intro hξ m hm
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
          · exact hξ.1 m hm
          · exact hξ.2
      -- Proof comment: split the length-`n + 1` avoidance condition into the length-`n` prefix
      -- avoidance and the one-coordinate constraint at time `n`.
      rw [hEq]
      refine (avoidBeforePathEvent_measurable B n).inter ?_
      change MeasurableSet (((fun ξ : ℕ → E ↦ ξ n) ⁻¹' Bᶜ))
      exact
        (measurable_pi_apply n)
          (by simpa using (MeasurableSet.of_discrete : MeasurableSet B))

/-- On path space, the sink-hit event is the explicit first-entrance
event "avoid `insert x A` before time `n` and hit `A` at time `n`". -/
private def collapsedBoundaryHitPathEvent
    (x : E) (A : Set E) : Set (ℕ → E) :=
  {ξ | ∃ n : ℕ, ξ n ∈ A ∧ ∀ m < n, ξ m ∉ insert x A}

/-- The path-space first-entrance description of the collapsed sink-hit
event is measurable. -/
private theorem collapsedBoundaryHitPathEvent_measurable
    (x : E) (A : Set E) :
    MeasurableSet (collapsedBoundaryHitPathEvent x A) := by
  classical
  have hEq :
      collapsedBoundaryHitPathEvent x A =
        ⋃ n : ℕ, ({ξ : ℕ → E | ξ n ∈ A} ∩ {ξ : ℕ → E | ∀ m < n, ξ m ∉ insert x A}) := by
    ext ξ
    simp [collapsedBoundaryHitPathEvent, and_left_comm, and_assoc]
  rw [hEq]
  refine MeasurableSet.iUnion fun n ↦ ?_
  refine ((measurable_pi_apply n) ?_).inter ?_
  · simpa using (MeasurableSet.of_discrete : MeasurableSet A)
  · exact avoidBeforePathEvent_measurable (insert x A) n

/-- Hitting `insert x A` from time `0` and stopping in `A` is
equivalent to an explicit first-entrance witness into `A` while avoiding `insert x A` earlier. -/
private theorem collapsedBoundaryHitEvent_iff_exists
    {Ω' : Type*} [MeasurableSpace Ω'] (u : ℕ → Ω' → E)
    (x : E) (A : Set E) (ω : Ω') :
    (hittingAfter u (insert x A) 0 ω < ⊤ ∧
        stoppedValue u (hittingAfter u (insert x A) 0) ω ∈ A) ↔
      ∃ n : ℕ, u n ω ∈ A ∧ ∀ m < n, u m ω ∉ insert x A := by
  classical
  let s : Set E := insert x A
  constructor
  · rintro ⟨hfin, hstop⟩
    have hne_top : hittingAfter u s 0 ω ≠ ⊤ := ne_of_lt hfin
    lift hittingAfter u s 0 ω to ℕ using hne_top with n hn
    have hidx : (hittingAfter u s 0 ω).untopA = n := by
      rw [← hn, WithTop.untopA_eq_untop (by simp)]
      exact (WithTop.untop_eq_iff (by simp)).2 rfl
    have hnA : u n ω ∈ A := by
      -- Proof comment: after identifying the finite hitting time with `n`, the stopped-value
      -- condition is exactly the claim that the hit lands in `A`.
      change stoppedValue u (hittingAfter u s 0) ω ∈ A at hstop
      rw [stoppedValue, hidx] at hstop
      exact hstop
    refine ⟨n, hnA, ?_⟩
    intro m hm
    have hm_lt_hit : (m : ℕ∞) < hittingAfter u s 0 ω := by
      have hm_top : (m : ℕ∞) < (n : ℕ∞) := by
        simpa using hm
      rw [← hn]
      exact hm_top
    -- Proof comment: every time strictly before the first hit must stay outside `insert x A`.
    exact
      notMem_of_lt_hittingAfter (u := u) (s := s) (n := 0) (ω := ω) (k := m) hm_lt_hit
        (by simp)
  · rintro ⟨n, hnA, havoid⟩
    have hhit_le_n :
        hittingAfter u s 0 ω ≤ n :=
      hittingAfter_le_of_mem (u := u) (s := s) (n := 0) (i := n) (ω := ω) (by simp) <| by
        simp [s, hnA]
    have hne_top : hittingAfter u s 0 ω ≠ ⊤ := by
      intro htop
      simpa [htop] using hhit_le_n
    lift hittingAfter u s 0 ω to ℕ using hne_top with t ht
    have hidx : (hittingAfter u s 0 ω).untopA = t := by
      rw [← ht, WithTop.untopA_eq_untop (by simp)]
      exact (WithTop.untop_eq_iff (by simp)).2 rfl
    have htn : t ≤ n := by
      simpa using hhit_le_n
    have hne_top0 : hittingAfter u s 0 ω ≠ ⊤ := by
      intro htop
      have ht_top : (t : ℕ∞) = ⊤ := by
        exact ht.trans htop
      simpa using ht_top
    have ht_mem : u t ω ∈ s := by
      simpa [hidx] using
        hittingAfter_mem_set_of_ne_top (u := u) (s := s) (n := 0) (ω := ω) hne_top0
    have hnot_lt : ¬ t < n := by
      intro hlt
      exact (havoid t hlt) ht_mem
    have htn_eq : t = n := le_antisymm htn (not_lt.mp hnot_lt)
    have hltop : hittingAfter u s 0 ω < ⊤ := lt_top_iff_ne_top.mpr hne_top0
    refine ⟨hltop, ?_⟩
    -- Proof comment: the first hit cannot occur before the witness time `n`, so the stopped value
    -- is exactly `u n`, which already lies in `A`.
    change stoppedValue u (hittingAfter u s 0) ω ∈ A
    rw [stoppedValue, hidx, htn_eq]
    exact hnA

/-- Evaluating the coordinate path of `u` on the path-space hit event
recovers the original collapsed boundary-hit event. -/
private theorem path_mem_collapsedBoundaryHitPathEvent_iff
    {Ω' : Type*} [MeasurableSpace Ω'] (u : ℕ → Ω' → E)
    (x : E) (A : Set E) (ω : Ω') :
    (fun n : ℕ ↦ u n ω) ∈ collapsedBoundaryHitPathEvent x A ↔
      ω ∈ collapsedBoundaryHitEvent u x A := by
  classical
  simpa [collapsedBoundaryHitPathEvent, Set.mem_ofPred_eq] using!
    (collapsedBoundaryHitEvent_iff_exists u x A ω).symm

/-- If the start state is already outside `insert x A`, then the
collapsed sink-hit event is exactly the shifted path-space hit event after one step. -/
private theorem shiftedFuturePath_mem_collapsedBoundaryHitPathEvent_iff
    {Ω' : Type*} [MeasurableSpace Ω'] (u : ℕ → Ω' → E)
    (x : E) (A : Set E) {ω : Ω'}
    (hstart : u 0 ω ∉ insert x A) :
    futurePath u 1 ω ∈ collapsedBoundaryHitPathEvent x A ↔
      ω ∈ collapsedBoundaryHitEvent u x A := by
  classical
  rw [show ω ∈ collapsedBoundaryHitEvent u x A ↔
      ∃ n : ℕ, u n ω ∈ A ∧ ∀ m < n, u m ω ∉ insert x A from
        collapsedBoundaryHitEvent_iff_exists u x A ω]
  constructor
  · rintro ⟨n, hnA, havoid⟩
    refine ⟨n + 1, ?_, ?_⟩
    · simpa [futurePath, Nat.add_comm] using hnA
    · intro m hm
      cases m with
      | zero =>
          simpa using hstart
      | succ m =>
          have hm_lt : m < n := by
            simpa using hm
          simpa [futurePath, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
            Nat.add_left_comm] using havoid m hm_lt
  · rintro ⟨n, hnA, havoid⟩
    have hn_ne_zero : n ≠ 0 := by
      intro hn0
      exact hstart <| by simpa [hn0] using Or.inr hnA
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne_zero
    refine ⟨k, ?_, ?_⟩
    · simpa [futurePath, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hnA
    · intro m hm
      have hm' : m + 1 < k + 1 := Nat.succ_lt_succ hm
      simpa [futurePath, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using havoid (m + 1) hm'

/-- If the shifted path hits the collapsed sink event, then the
original trajectory reaches `A` at a positive time before any positive-time return to `x`. -/
private theorem shiftedFuturePath_mem_collapsedBoundaryHitPathEvent_imp_escapeEvent
    {Ω' : Type*} [MeasurableSpace Ω'] (u : ℕ → Ω' → E)
    (x : E) (A : Set E) (hxA : x ∉ A) (ω : Ω') :
    futurePath u 1 ω ∈ collapsedBoundaryHitPathEvent x A →
      ∃ n : ℕ, 0 < n ∧ u n ω ∈ A ∧
        ∀ m : ℕ, 0 < m → m ≤ n → u m ω ≠ x := by
  classical
  intro hω
  rcases hω with ⟨n, hnA, havoid⟩
  refine ⟨n + 1, Nat.succ_pos _, ?_, ?_⟩
  · simpa [futurePath, Nat.add_comm] using hnA
  · intro m hm_pos hm_le
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
    intro hmx
    by_cases hk : k = n
    · subst hk
      have hx_mem : x ∈ A := by
        simpa [futurePath, Nat.add_comm, hmx] using hnA
      exact hxA hx_mem
    · have hk_lt : k < n := lt_of_le_of_ne (by simpa using hm_le) hk
      have hnot_mem := havoid k hk_lt
      exact hnot_mem <| by simp [futurePath, hmx]

/-- The voltage on the sink-collapsed carrier is the boundary-hit
probability of `A` before the first hit of `x`, with the sink normalized to `1`. -/
private def collapsedBoundaryVoltage
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    (x : E) (A : Set E) :
    ({y : E // y ∉ A} ⊕ Unit) → ℝ
  | Sum.inl y => ((P y.1 : Measure Ω).real (collapsedBoundaryHitEvent X x A))
  | Sum.inr _ => 1

/-- Extend the collapsed boundary voltage back to the ambient state
space by fixing value `0` at `x` and value `1` on the target `A`. -/
private def collapsedBoundaryVoltageAmbient
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    (x : E) (A : Set E) : E → ℝ := by
  classical
  exact fun y ↦
    if y = x then 0 else if y ∈ A then 1 else
      ((P y : Measure Ω).real (collapsedBoundaryHitEvent X x A))

/-- The collapsed boundary-hit event is measurable because it is the
preimage of the measurable path-space event under the realized full-path map. -/
private theorem collapsedBoundaryHitEvent_measurable
    {p : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    (x : E) (A : Set E) :
    MeasurableSet (collapsedBoundaryHitEvent X x A) := by
  classical
  let path : Ω → ℕ → E := fun ω n ↦ X n ω
  have hpath_meas : Measurable path := by
    -- Proof comment: the full realized path is measurable coordinatewise.
    refine measurable_pi_iff.2 fun n ↦ ?_
    exact
      (inferInstance : IsMarkovProcessRealization
        (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).measurable_process n
  have hpre :
      path ⁻¹' collapsedBoundaryHitPathEvent x A = collapsedBoundaryHitEvent X x A := by
    ext ω
    simpa [path, Set.mem_ofPred_eq] using
      (path_mem_collapsedBoundaryHitPathEvent_iff (u := X) x A ω)
  rw [← hpre]
  exact (collapsedBoundaryHitPathEvent_measurable x A).preimage hpath_meas

/-- The collapsed sink carries unit voltage by definition. -/
@[simp] private theorem collapsedBoundaryVoltage_sink
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    (x : E) (A : Set E) :
    collapsedBoundaryVoltage (P := P) (X := X) x A (Sum.inr ()) = 1 := by
  classical
  -- Proof comment: the sink value is the normalization built into the owner definition.
  rfl

/-- The visible start vertex has voltage `0` because the time-`0`
boundary hit of `insert x A` is already at `x`, never in `A`. -/
private theorem collapsedBoundaryVoltage_start
    {p : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    (x : E) (A : Set E) (hxA : x ∉ A) :
    collapsedBoundaryVoltage (P := P) (X := X) x A (Sum.inl ⟨x, hxA⟩) = 0 := by
  classical
  -- Proof comment: starting at `x` makes the first hit of `insert x A` occur immediately at
  -- `x`, so the sink-side event is empty.
  let μ : Measure Ω := (P x : Measure Ω)
  have hstart_meas : MeasurableSet {ω | X 0 ω = x} := by
    simpa [Set.preimage] using
      ((inferInstance : IsMarkovProcessRealization
        (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).measurable_process 0)
        (measurableSet_singleton x)
  have hstart_one : μ {ω | X 0 ω = x} = 1 := by
    have hmap : μ.map (X 0) = Measure.dirac x := by
      simpa [μ] using
        (inferInstance : IsMarkovProcessRealization
          (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).initial_eq x
    calc
      μ {ω | X 0 ω = x} = (μ.map (X 0)) ({x} : Set E) := by
        symm
        simpa [Set.preimage] using
          (Measure.map_apply
            ((inferInstance : IsMarkovProcessRealization
              (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).measurable_process 0)
            (measurableSet_singleton x))
      _ = 1 := by simp [hmap]
  have hstart : ∀ᵐ ω ∂μ, X 0 ω = x :=
    (mem_ae_iff_prob_eq_one hstart_meas).2 hstart_one
  have hzero :
      μ (collapsedBoundaryHitEvent X x A) = 0 := by
    have hEventAE : collapsedBoundaryHitEvent X x A =ᵐ[μ] (∅ : Set Ω) := by
      filter_upwards [hstart] with ω hω
      apply propext
      constructor
      · intro hωEvent
        have hτ0 :
            hittingAfter X (insert x A) 0 ω = 0 := by
          refine le_antisymm ?_ (le_hittingAfter (u := X) (s := insert x A) (n := 0) ω)
          exact hittingAfter_le_of_mem (u := X) (s := insert x A) (n := 0) (ω := ω)
            (by simp) (by left; exact hω)
        have hstop : stoppedValue X (hittingAfter X (insert x A) 0) ω = x := by
          simpa [stoppedValue, hτ0] using hω
        have hx_mem_A : x ∈ A := by
          simpa [collapsedBoundaryHitEvent, hstop] using hωEvent.2
        exact (hxA hx_mem_A).elim
      · intro hωFalse
        exact False.elim hωFalse
    rw [measure_congr hEventAE]
    simp
  -- Proof comment: the visible start value is the real measure of that empty sink-hit event.
  simp [collapsedBoundaryVoltage, Measure.real_def, μ, hzero]

/-- Away from `insert x A`, the ambient voltage equals the shifted
path-space hit indicator integrated under the start law `P y`. -/
private theorem collapsedBoundaryVoltageAmbient_eq_shiftedIndicatorIntegral
    {p : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    (x : E) (A : Set E) {y : E} (hy : y ∉ insert x A) :
    collapsedBoundaryVoltageAmbient (P := P) (X := X) x A y =
      ∫ ω,
        Set.indicator (collapsedBoundaryHitPathEvent x A) (fun _ ↦ (1 : ℝ))
          (futurePath X 1 ω) ∂(P y : Measure Ω) := by
  classical
  let μ : Measure Ω := (P y : Measure Ω)
  have hyx : y ≠ x := by
    intro hy'
    exact hy (Or.inl hy')
  have hyA : y ∉ A := by
    intro hy'
    exact hy (Or.inr hy')
  have hEventMeas : MeasurableSet (collapsedBoundaryHitEvent X x A) :=
    collapsedBoundaryHitEvent_measurable (p := p) (P := P) (X := X) x A
  have hstart_ae : ∀ᵐ ω ∂μ, X 0 ω ∉ insert x A := by
    filter_upwards [initialState_ae_eq_start_local (p := p) (P := P) (X := X) y] with ω hω
    simpa [hω] using hy
  have hIndicatorAE :
      (fun ω ↦
        Set.indicator (collapsedBoundaryHitPathEvent x A) (fun _ ↦ (1 : ℝ))
          (futurePath X 1 ω)) =ᵐ[μ]
        fun ω ↦ Set.indicator (collapsedBoundaryHitEvent X x A) (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [hstart_ae] with ω hω
    have hiff :
        futurePath X 1 ω ∈ collapsedBoundaryHitPathEvent x A ↔
          ω ∈ collapsedBoundaryHitEvent X x A :=
      shiftedFuturePath_mem_collapsedBoundaryHitPathEvent_iff (u := X) x A hω
    by_cases hEvent : ω ∈ collapsedBoundaryHitEvent X x A
    · have hmem : futurePath X 1 ω ∈ collapsedBoundaryHitPathEvent x A := hiff.mpr hEvent
      simp [Set.indicator, hEvent, hmem]
    · have hmem : futurePath X 1 ω ∉ collapsedBoundaryHitPathEvent x A := by
        intro hmem
        exact hEvent (hiff.mp hmem)
      simp [Set.indicator, hEvent, hmem]
  calc
    collapsedBoundaryVoltageAmbient (P := P) (X := X) x A y
        = μ.real (collapsedBoundaryHitEvent X x A) := by
            simp [collapsedBoundaryVoltageAmbient, hyx, hyA, μ]
    _ = ∫ ω,
          Set.indicator (collapsedBoundaryHitEvent X x A) (fun _ ↦ (1 : ℝ)) ω ∂μ := by
            symm
            exact MeasureTheory.integral_indicator_one (μ := μ) (s := collapsedBoundaryHitEvent X x A)
              hEventMeas
    _ = ∫ ω,
          Set.indicator (collapsedBoundaryHitPathEvent x A) (fun _ ↦ (1 : ℝ))
            (futurePath X 1 ω) ∂μ := by
              symm
              exact MeasureTheory.integral_congr_ae hIndicatorAE

/-- Integrating the path-space boundary-hit indicator against the
realized path law started from `z` recovers the ambient boundary voltage at `z`. -/
private theorem collapsedBoundaryVoltageAmbient_eq_pathIntegral
    {p : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    (x : E) {A : Set E} (hxA : x ∉ A) (z : E) :
    collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z =
      ∫ ξ,
        Set.indicator (collapsedBoundaryHitPathEvent x A) (fun _ ↦ (1 : ℝ)) ξ
          ∂realizationPathKernel (P := P) (X := X) z := by
  classical
  let κ := realizationPathKernel (P := P) (X := X)
  let pathMap : Ω → ℕ → E := fun ω n ↦ X n ω
  have hPathMeas : Measurable pathMap := by
    -- Proof comment: the full realized trajectory is measurable coordinatewise.
    refine measurable_pi_iff.2 fun n ↦ ?_
    exact
      (inferInstance : IsMarkovProcessRealization
        (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).measurable_process n
  have hEventMeas :
      MeasurableSet (collapsedBoundaryHitEvent X x A) :=
    collapsedBoundaryHitEvent_measurable (p := p) (P := P) (X := X) x A
  have hPathEventMeas :
      MeasurableSet (collapsedBoundaryHitPathEvent x A) :=
    collapsedBoundaryHitPathEvent_measurable x A
  have hPathReal :
      ((κ z).real (collapsedBoundaryHitPathEvent x A)) =
        ((P z : Measure Ω).real (collapsedBoundaryHitEvent X x A)) := by
    -- Proof comment: the trajectory pushforward kernel is exactly the pushforward of `P z` along the
    -- full realized trajectory, and the path event pulls back to the original boundary-hit event.
    rw [realizationPathKernel_apply]
    calc
      (((P z : Measure Ω).map pathMap).real (collapsedBoundaryHitPathEvent x A))
          = (P z : Measure Ω).real (pathMap ⁻¹' collapsedBoundaryHitPathEvent x A) := by
              exact
                MeasureTheory.map_measureReal_apply
                  (μ := (P z : Measure Ω)) (f := pathMap) hPathMeas hPathEventMeas
      _ = (P z : Measure Ω).real (collapsedBoundaryHitEvent X x A) := by
            congr 1
            ext ω
            simpa [pathMap, Set.mem_ofPred_eq] using
              (path_mem_collapsedBoundaryHitPathEvent_iff (u := X) x A ω)
  have hIntegralReal :
      ∫ ξ,
          Set.indicator (collapsedBoundaryHitPathEvent x A) (fun _ ↦ (1 : ℝ)) ξ
            ∂κ z =
        ((κ z).real (collapsedBoundaryHitPathEvent x A)) := by
    -- Proof comment: the indicator integral of a measurable path event is its real-valued
    -- probability under the chosen path law.
    exact
      MeasureTheory.integral_indicator_one
        (μ := κ z) (s := collapsedBoundaryHitPathEvent x A) hPathEventMeas
  by_cases hzx : z = x
  · subst z
    -- Proof comment: starting from `x`, the boundary-hit event has probability `0`, matching the
    -- prescribed ambient boundary value at the start vertex.
    calc
      collapsedBoundaryVoltageAmbient (P := P) (X := X) x A x = 0 := by
        simp [collapsedBoundaryVoltageAmbient]
      _ = collapsedBoundaryVoltage (P := P) (X := X) x A (Sum.inl ⟨x, hxA⟩) := by
        symm
        simpa using collapsedBoundaryVoltage_start (p := p) (P := P) (X := X) x A hxA
      _ = ((P x : Measure Ω).real (collapsedBoundaryHitEvent X x A)) := by
        rfl
      _ = ((κ x).real (collapsedBoundaryHitPathEvent x A)) := by
        symm
        exact hPathReal
      _ = ∫ ξ,
            Set.indicator (collapsedBoundaryHitPathEvent x A) (fun _ ↦ (1 : ℝ)) ξ
              ∂κ x := by
                symm
                exact hIntegralReal
  · by_cases hzA : z ∈ A
    · have hEventAE : ∀ᵐ ω ∂(P z : Measure Ω), ω ∈ collapsedBoundaryHitEvent X x A := by
        filter_upwards [initialState_ae_eq_start_local (p := p) (P := P) (X := X) z] with ω hω
        exact
          (collapsedBoundaryHitEvent_iff_exists (u := X) x A ω).2 <|
            ⟨0, by simpa [hω] using hzA, by
              intro m hm
              exact (Nat.not_lt_zero _ hm).elim⟩
      have hEventProb :
          (P z : Measure Ω) (collapsedBoundaryHitEvent X x A) = 1 :=
        (mem_ae_iff_prob_eq_one hEventMeas).1 hEventAE
      -- Proof comment: if the realized trajectory already starts in `A`, then the path event
      -- occurs immediately at time `0`, so its probability is `1`.
      calc
        collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z = 1 := by
          simp [collapsedBoundaryVoltageAmbient, hzx, hzA]
        _ = ((P z : Measure Ω).real (collapsedBoundaryHitEvent X x A)) := by
            simp [Measure.real_def, hEventProb]
        _ = ((κ z).real (collapsedBoundaryHitPathEvent x A)) := by
            symm
            exact hPathReal
        _ = ∫ ξ,
              Set.indicator (collapsedBoundaryHitPathEvent x A) (fun _ ↦ (1 : ℝ)) ξ
                ∂κ z := by
                  symm
                  exact hIntegralReal
    · -- Proof comment: away from the boundary, the ambient extension is defined by the real mass
      -- of the original boundary-hit event, so only the path-law rewrite remains.
      calc
        collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z =
            ((P z : Measure Ω).real (collapsedBoundaryHitEvent X x A)) := by
              simp [collapsedBoundaryVoltageAmbient, hzx, hzA]
        _ = ((κ z).real (collapsedBoundaryHitPathEvent x A)) := by
            symm
            exact hPathReal
        _ = ∫ ξ,
              Set.indicator (collapsedBoundaryHitPathEvent x A) (fun _ ↦ (1 : ℝ)) ξ
                ∂κ z := by
                  symm
                  exact hIntegralReal

/-- Away from the boundary `insert x A`, the ambient voltage and the
visible collapsed voltage are the same quantity. -/
private theorem collapsedBoundaryVoltageAmbient_eq_visible
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    (x : E) {A : Set E} (y : {z : E // z ∉ A}) (hyx : y.1 ≠ x) :
    collapsedBoundaryVoltageAmbient (P := P) (X := X) x A y.1 =
      collapsedBoundaryVoltage (P := P) (X := X) x A (Sum.inl y) := by
  classical
  -- Proof comment: on visible interior vertices, both owners are defined by the same boundary-hit
  -- probability; only the boundary cases `x` and `A` were separated in the ambient extension.
  simp [collapsedBoundaryVoltageAmbient, collapsedBoundaryVoltage, hyx, y.2]

/-- The ambient boundary voltage is always bounded by `1` in absolute
value. -/
private theorem collapsedBoundaryVoltageAmbient_norm_le_one
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    (x : E) (A : Set E) (z : E) :
    ‖collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z‖ ≤ 1 := by
  classical
  -- Proof comment: the ambient extension only takes the boundary values `0` and `1`, or the real
  -- mass of a measurable event under a probability measure.
  by_cases hzx : z = x
  · simp [collapsedBoundaryVoltageAmbient, hzx]
  · by_cases hzA : z ∈ A
    · simp [collapsedBoundaryVoltageAmbient, hzx, hzA]
    · have hprob_le :
        ((P z : Measure Ω).real (collapsedBoundaryHitEvent X x A)) ≤ 1 := by
        exact
          MeasureTheory.measureReal_le_one
            (μ := (P z : Measure Ω)) (s := collapsedBoundaryHitEvent X x A)
      have hprob_nonneg :
          0 ≤ ((P z : Measure Ω).real (collapsedBoundaryHitEvent X x A)) :=
        ENNReal.toReal_nonneg
      rw [collapsedBoundaryVoltageAmbient, ite_eq_right hzx, ite_eq_right hzA,
        Real.norm_of_nonneg hprob_nonneg]
      exact hprob_le

/-- Integrating the shifted collapsed-boundary hit indicator under the
start law `P y` equals the one-step average of the corresponding path-kernel row masses. -/
private theorem collapsedBoundaryHitFuturePath_real_eq_pathKernelAverage
    {p : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    (x : E) (A : Set E) (y : E) :
    (P y : Measure Ω).real ((futurePath X 1) ⁻¹' collapsedBoundaryHitPathEvent x A) =
      ∫ z,
        (realizationPathKernel (P := P) (X := X) z).real (collapsedBoundaryHitPathEvent x A)
        ∂((discreteMatrixKernel p) y) := by
  classical
  let μ : Measure Ω := (P y : Measure Ω)
  let B : Set (ℕ → E) := collapsedBoundaryHitPathEvent x A
  let futureIndicator : Ω → ℝ := fun ω ↦
    Set.indicator B (fun _ ↦ (1 : ℝ)) (futurePath X 1 ω)
  let rowMass : E → ℝ := fun z ↦
    (realizationPathKernel (P := P) (X := X) z).real B
  let hReal :
      IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X := inferInstance
  have hB : MeasurableSet B := collapsedBoundaryHitPathEvent_measurable x A
  have hfuturePath_meas : Measurable (futurePath X 1) :=
    measurable_futurePath X hReal.measurable_process 1
  have hMarkov : IsTimeHomogeneousMarkovProcess X P
      (realizationPathKernel (P := P) (X := X)) :=
    realizationPathKernel_isTimeHomogeneousMarkovProcess
      (p := p) (P := P) (X := X)
  have hgenerated_le :
      generatedFiltrationSpace X 1 ≤ ‹MeasurableSpace Ω› :=
    generatedFiltrationSpace_le_ambient X hReal.measurable_process 1
  have hcondAE :
      μ[fun ω ↦ futureIndicator ω | generatedFiltrationSpace X 1] =ᵐ[μ]
        fun ω ↦ rowMass (X 1 ω) := by
    let g : (ℕ → E) → ℝ := fun ξ ↦ Set.indicator B (fun _ ↦ (1 : ℝ)) ξ
    have hg_meas : Measurable g := by
      -- Proof comment: `g` is the measurable indicator of the path-space hit event.
      exact Measurable.indicator measurable_const (collapsedBoundaryHitPathEvent_measurable x A)
    have hg_bdd : Bornology.IsBounded (Set.range g) := by
      simpa [g] using isBounded_range_indicator_one B
    let κ := realizationPathKernel (P := P) (X := X)
    have hOrdered : HasOrderedFutureFormula X P κ :=
      IsTimeHomogeneousMarkovProcess.orderedFutureFormula X P κ
        (fun {i j} _ ↦ j - i) (fun h ↦ Nat.sub_add_cancel h) Nat.zero_le
        (hMarkov := hMarkov)
    have hPath := HasOrderedFutureFormula.toFuturePathFormula X P κ
      hReal.measurable_process hOrdered
    have hAE := hPath hg_meas hg_bdd 1 y (Nat.zero_le 1)
    filter_upwards [hAE] with ω hω
    simpa [g, futureIndicator, rowMass, κ, MeasureTheory.integral_indicator_one,
      hB]
      using hω
  have hfutureIntegral :
      ∫ ω, futureIndicator ω ∂μ = ∫ ω, rowMass (X 1 ω) ∂μ := by
    -- Proof comment: integrate the conditional-expectation identity over the ambient measure.
    calc
      ∫ ω, futureIndicator ω ∂μ
          = ∫ ω, μ[fun a ↦ futureIndicator a | generatedFiltrationSpace X 1] ω ∂μ := by
              symm
              simpa using (integral_condExp hgenerated_le : _)
      _ = ∫ ω, rowMass (X 1 ω) ∂μ := by
            exact integral_congr_ae hcondAE
  have htransitionIntegral :
      ∫ ω, rowMass (X 1 ω) ∂μ =
        ∫ z, rowMass z ∂((discreteMatrixKernel p) y) := by
    -- Proof comment: replace the time-`1` marginal of the realization by the one-step kernel.
    simpa [μ] using
      (markovRealization_integral_comp_transition_eq
        (p := p) (P := P) (X := X) (g := rowMass) y 1)
  calc
    (P y : Measure Ω).real ((futurePath X 1) ⁻¹' B)
        = ∫ ω, futureIndicator ω ∂μ := by
            have hIndicatorIntegral :
                ∫ ω, futureIndicator ω ∂μ =
                  (P y : Measure Ω).real ((futurePath X 1) ⁻¹' B) := by
              simpa [μ, futureIndicator] using!
                (MeasureTheory.integral_indicator_one
                  (μ := μ)
                  (s := (futurePath X 1) ⁻¹' B)
                  (hB.preimage hfuturePath_meas))
            exact hIndicatorIntegral.symm
    _ = ∫ ω, rowMass (X 1 ω) ∂μ := hfutureIntegral
    _ = ∫ z, rowMass z ∂((discreteMatrixKernel p) y) := htransitionIntegral

/-- Away from the boundary `insert x A`, the ambient first-hit voltage
is the one-step average of its future values. -/
private theorem collapsedBoundaryVoltageAmbient_average_eq
    {p : E → E → ℝ≥0∞} {C : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsRandomWalkWithWeights p C]
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    (x : E) {A : Set E} (hxA : x ∉ A) {y : E} (hy : y ∉ insert x A) :
    collapsedBoundaryVoltageAmbient (P := P) (X := X) x A y =
      ∫ z, collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z
        ∂((discreteMatrixKernel p) y) := by
  classical
  let B : Set (ℕ → E) := collapsedBoundaryHitPathEvent x A
  have hB : MeasurableSet B := collapsedBoundaryHitPathEvent_measurable x A
  have hfuturePath_meas : Measurable (futurePath X 1) := by
    exact
      measurable_futurePath X
        (inferInstance : IsMarkovProcessRealization
          (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).measurable_process 1
  calc
    collapsedBoundaryVoltageAmbient (P := P) (X := X) x A y
        = (P y : Measure Ω).real ((futurePath X 1) ⁻¹' B) := by
            calc
              collapsedBoundaryVoltageAmbient (P := P) (X := X) x A y
                  = ∫ ω, Set.indicator B (fun _ ↦ (1 : ℝ)) (futurePath X 1 ω)
                      ∂(P y : Measure Ω) := by
                        simpa [B] using
              collapsedBoundaryVoltageAmbient_eq_shiftedIndicatorIntegral
                            (p := p) (P := P) (X := X) x A hy
              _ = (P y : Measure Ω).real ((futurePath X 1) ⁻¹' B) := by
                    have hIndicatorIntegral :
                        ∫ ω, Set.indicator B (fun _ ↦ (1 : ℝ)) (futurePath X 1 ω)
                            ∂(P y : Measure Ω) =
                          (P y : Measure Ω).real ((futurePath X 1) ⁻¹' B) := by
                      simpa [B] using!
                        (MeasureTheory.integral_indicator_one
                          (μ := (P y : Measure Ω))
                          (s := (futurePath X 1) ⁻¹' B)
                          (hB.preimage hfuturePath_meas))
                    exact hIndicatorIntegral
    _ = ∫ z,
          (realizationPathKernel (P := P) (X := X) z).real B
            ∂((discreteMatrixKernel p) y) := by
              simpa [B] using
                collapsedBoundaryHitFuturePath_real_eq_pathKernelAverage
                  (p := p) (P := P) (X := X) x A y
    _ = ∫ z, collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z
          ∂((discreteMatrixKernel p) y) := by
            refine integral_congr_ae <| Filter.Eventually.of_forall fun z ↦ ?_
            -- Proof comment: each path-kernel row mass is exactly the ambient boundary voltage at
            -- the corresponding state.
            simpa [B, MeasureTheory.integral_indicator_one,
              collapsedBoundaryHitPathEvent_measurable x A] using
              (collapsedBoundaryVoltageAmbient_eq_pathIntegral
                (p := p) (P := P) (X := X) x (A := A) hxA z).symm

/-- The positive-time escape event from `x` to `A` is exactly the
one-step future-path version of the collapsed boundary-hit event. -/
private theorem escapeEvent_iff_futurePath_mem_collapsedBoundaryHitPathEvent
    {Ω' : Type*} [MeasurableSpace Ω'] (u : ℕ → Ω' → E)
    (x : E) (A : Set E) (hxA : x ∉ A) (ω : Ω') :
    (∃ n : ℕ, 0 < n ∧ u n ω ∈ A ∧
      ∀ m : ℕ, 0 < m → m ≤ n → u m ω ≠ x) ↔
        futurePath u 1 ω ∈ collapsedBoundaryHitPathEvent x A := by
  classical
  constructor
  · rintro ⟨n, hn_pos, hnA, havoid⟩
    let S : Set ℕ := {k | 0 < k ∧ u k ω ∈ A}
    have hS : ∃ k, k ∈ S := ⟨n, hn_pos, hnA⟩
    let k := Nat.find hS
    have hk_pos : 0 < k := (Nat.find_spec hS).1
    have hkA : u k ω ∈ A := (Nat.find_spec hS).2
    have hk_le_n : k ≤ n := Nat.find_min' hS ⟨hn_pos, hnA⟩
    obtain ⟨m, hm_eq : k = m + 1⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
    refine ⟨m, ?_, ?_⟩
    · simpa [futurePath, hm_eq, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hkA
    · intro j hj
      have hj_lt_k : j + 1 < k := by
        simpa [hm_eq] using Nat.succ_lt_succ hj
      have hnotA : u (j + 1) ω ∉ A := by
        intro hjA
        exact Nat.not_lt_of_ge (Nat.find_min' hS ⟨Nat.succ_pos j, hjA⟩) hj_lt_k
      have hj_succ_le_n : j + 1 ≤ n := by
        have hm_succ_le_n : m + 1 ≤ n := by
          simpa [hm_eq] using hk_le_n
        have hm_le_n : m ≤ n := le_trans (Nat.le_succ m) hm_succ_le_n
        exact le_trans (Nat.succ_le_of_lt hj) hm_le_n
      have hnotx : u (j + 1) ω ≠ x := by
        exact havoid (j + 1) (Nat.succ_pos j) hj_succ_le_n
      have hnot_mem : u (j + 1) ω ∉ insert x A := by
        simp [hnotx, hnotA]
      simpa [futurePath, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm]
        using hnot_mem
  · intro hfuture
    exact
      shiftedFuturePath_mem_collapsedBoundaryHitPathEvent_imp_escapeEvent
        (u := u) x A hxA ω <| by
          simpa [futurePath] using hfuture


/-- The ambient and collapsed voltages agree on every visible
vertex, including the visible copy of the start state. -/
private theorem collapsedBoundaryVoltageAmbient_eq_visibleValue
    {p : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    (x : E) {A : Set E} (hxA : x ∉ A) (z : {y : E // y ∉ A}) :
    collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z.1 =
      collapsedBoundaryVoltage (P := P) (X := X) x A (Sum.inl z) := by
  classical
  by_cases hzx : z.1 = x
  · have hz_eq : z = ⟨x, hxA⟩ := Subtype.ext hzx
    subst hz_eq
    -- Proof comment: the visible start vertex carries the boundary value `0` in both owners.
    simpa [collapsedBoundaryVoltageAmbient] using
      (collapsedBoundaryVoltage_start (p := p) (P := P) (X := X) x A hxA).symm
  · -- Proof comment: away from the start vertex, the ambient and collapsed owners coincide by
    -- construction.
    exact collapsedBoundaryVoltageAmbient_eq_visible (P := P) (X := X) x z hzx

/-- The real-valued collapsed sink edge is exactly the target-side real
row sum of the ambient conductance. -/
private theorem cofiniteTargetCollapse_left_sink_toReal
    {p : E → E → ℝ≥0∞} {C : E → E → ℝ≥0∞}
    [IsRandomWalkWithWeights p C] {A : Set E} (y : {z : E // z ∉ A}) :
    (collapseConductance C A (Sum.inl y) (Sum.inr ())).toReal =
      ∑' z : E, @ite ℝ (z ∈ A) (Classical.propDecidable (z ∈ A)) (C y.1 z).toReal 0 := by
  classical
  let hWalk : IsRandomWalkWithWeights p C := inferInstance
  have hconductance_lt_top : conductance C y.1 < ∞ := hWalk.conductance_lt_top y.1
  have hCrow_ne_top : (∑' z : E, C y.1 z) ≠ ∞ := by
    simpa [conductance] using hconductance_lt_top.ne
  have hCrow_toReal : Summable (fun z : E ↦ (C y.1 z).toReal) :=
    ENNReal.summable_toReal hCrow_ne_top
  have hsummable :
      Summable (fun z : E ↦ if z ∈ A then (C y.1 z).toReal else 0) := by
    -- Proof comment: the target-side real row is dominated by the full real row of `C`.
    refine Summable.of_nonneg_of_le
      (fun z ↦ by
        by_cases hz : z ∈ A <;> simp [hz])
      (fun z ↦ by
        by_cases hz : z ∈ A <;> simp [hz])
      hCrow_toReal
  have hsink_ne_top :
      (∑' z : E, if z ∈ A then C y.1 z else 0) ≠ ∞ := by
    -- Proof comment: the collapsed sink edge is bounded by the full conductance at `y`.
    exact ne_of_lt <|
      lt_of_le_of_lt
        (cofiniteTargetCollapse_left_sink_le_conductance (C := C) A y)
        hconductance_lt_top
  have hentry_ne_top : ∀ z : E, C y.1 z ≠ ∞ := by
    intro z
    apply ne_of_lt
    have hle : C y.1 z ≤ conductance C y.1 := by
      simpa [conductance] using (ENNReal.le_tsum z : C y.1 z ≤ ∑' w : E, C y.1 w)
    exact lt_of_le_of_lt hle hconductance_lt_top
  have hofReal :
      ENNReal.ofReal (∑' z : E, if z ∈ A then (C y.1 z).toReal else 0) =
        ∑' z : E, if z ∈ A then C y.1 z else 0 := by
    calc
      ENNReal.ofReal (∑' z : E, if z ∈ A then (C y.1 z).toReal else 0)
          = ∑' z : E, ENNReal.ofReal (if z ∈ A then (C y.1 z).toReal else 0) := by
              exact ENNReal.ofReal_tsum_of_nonneg
                (fun z ↦ by
                  by_cases hz : z ∈ A <;> simp [hz])
                hsummable
      _ = ∑' z : E, if z ∈ A then C y.1 z else 0 := by
            refine tsum_congr fun z ↦ ?_
            by_cases hz : z ∈ A
            · simp [hz, hentry_ne_top z]
            · simp [hz]
  have htoReal := congrArg ENNReal.toReal hofReal
  calc
    (collapseConductance C A (Sum.inl y) (Sum.inr ())).toReal
        = (∑' z : E, if z ∈ A then C y.1 z else 0).toReal := by
            simp [collapseConductance]
    _ = ∑' z : E, if z ∈ A then (C y.1 z).toReal else 0 := by
          symm
          calc
            (∑' z : E, if z ∈ A then (C y.1 z).toReal else 0)
                = (ENNReal.ofReal
                    (∑' z : E, if z ∈ A then (C y.1 z).toReal else 0)).toReal := by
                      rw [ENNReal.toReal_ofReal]
                      exact tsum_nonneg fun z ↦ by
                        by_cases hz : z ∈ A <;> simp [hz, ENNReal.toReal_nonneg]
            _ = (∑' z : E, if z ∈ A then C y.1 z else 0).toReal := htoReal

/-- The positive-time escape probability is the one-step average of the
ambient collapsed boundary voltage, in executable scope for the weighted bridge. -/
private theorem escapeToSetProbability_eq_averageCollapsedBoundaryVoltageAmbient
    {p : E → E → ℝ≥0∞} {C : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsRandomWalkWithWeights p C]
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    (x : E) {A : Set E} (hxA : x ∉ A) :
    (escapeToSetProbability P X x A).toReal =
      ∫ z, collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z
        ∂((discreteMatrixKernel p) x) := by
  classical
  have hEvent :
      {ω | ∃ n : ℕ, 0 < n ∧ X n ω ∈ A ∧ ∀ m : ℕ, 0 < m → m ≤ n → X m ω ≠ x} =
        (futurePath X 1) ⁻¹' collapsedBoundaryHitPathEvent x A := by
    ext ω
    exact
      escapeEvent_iff_futurePath_mem_collapsedBoundaryHitPathEvent
        (u := X) x A hxA ω
  -- Proof comment: rewrite the escape event as the one-step future-path hit event, then average
  -- the path-kernel row masses and identify each mass with the ambient collapsed voltage.
  calc
    (escapeToSetProbability P X x A).toReal
        = (P x : Measure Ω).real ((futurePath X 1) ⁻¹'
            collapsedBoundaryHitPathEvent x A) := by
            rw [escapeToSetProbability_def, measureReal_def, hEvent]
    _ = ∫ z,
          (realizationPathKernel (P := P) (X := X) z).real (collapsedBoundaryHitPathEvent x A)
            ∂((discreteMatrixKernel p) x) := by
              simpa using
                collapsedBoundaryHitFuturePath_real_eq_pathKernelAverage
                  (p := p) (P := P) (X := X) x A x
    _ = ∫ z, collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z
          ∂((discreteMatrixKernel p) x) := by
            refine integral_congr_ae <| Filter.Eventually.of_forall fun z ↦ ?_
            simpa [MeasureTheory.integral_indicator_one,
              collapsedBoundaryHitPathEvent_measurable x A] using
              (collapsedBoundaryVoltageAmbient_eq_pathIntegral
                (p := p) (P := P) (X := X) x (A := A) hxA z).symm

/-- Away from `insert x A`, the ambient first-hit voltage is the
one-step average of its future values, in executable scope for the weighted bridge. -/
private theorem collapsedBoundaryVoltageAmbient_average_eq_visibleRow
    {p : E → E → ℝ≥0∞} {C : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsRandomWalkWithWeights p C]
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    (x : E) {A : Set E} (hxA : x ∉ A) {y : E} (hy : y ∉ insert x A) :
    collapsedBoundaryVoltageAmbient (P := P) (X := X) x A y =
      ∫ z, collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z
        ∂((discreteMatrixKernel p) y) := by
  classical
  exact
    collapsedBoundaryVoltageAmbient_average_eq
      (p := p) (C := C) (P := P) (X := X) x hxA hy

/-- Away from the collapsed boundary `{x, sink}`, the first-hit voltage
solves the weighted row equation of the sink-collapsed network. -/
private theorem collapsedBoundaryVoltage_weightedRow
    {p : E → E → ℝ≥0∞} {C : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsRandomWalkWithWeights p C]
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    (x : E) {A : Set E} [Fintype {y : E // y ∉ A}]
    (hxA : x ∉ A) (y : {z : E // z ∉ A}) (hyx : y.1 ≠ x) :
    (conductance (collapseConductance C A) (Sum.inl y)).toReal *
        collapsedBoundaryVoltage (P := P) (X := X) x A (Sum.inl y) =
      ∑ z : ({z : E // z ∉ A} ⊕ Unit),
        (collapseConductance C A (Sum.inl y) z).toReal *
          collapsedBoundaryVoltage (P := P) (X := X) x A z := by
  classical
  let hWalk : IsRandomWalkWithWeights p C := inferInstance
  have hy : y.1 ∉ insert x A := by
    -- Proof comment: a visible vertex of the collapsed network lies outside both the start state
    -- and the target set.
    simp [hyx, y.2]
  have hconductance_lt_top : conductance C y.1 < ∞ := hWalk.conductance_lt_top y.1
  have hconductance_ne_zero : conductance C y.1 ≠ 0 :=
    hWalk.conductance_ne_zero y.1
  have hconductance_toReal_ne_zero : (conductance C y.1).toReal ≠ 0 := by
    exact ENNReal.toReal_ne_zero.mpr ⟨hconductance_ne_zero, hconductance_lt_top.ne⟩
  have hp_row_ne_top : (∑' z : E, p y.1 z) ≠ ∞ := by
    -- Proof comment: the transition row is stochastic, hence its total mass is `1`.
    rw [hWalk.isStochastic y.1]
    simp
  have hp_row_summable : Summable (fun z : E ↦ (p y.1 z).toReal) :=
    ENNReal.summable_toReal hp_row_ne_top
  have hkernelNormSummable :
      Summable
        (fun z : E ↦
          (p y.1 z).toReal *
            ‖collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z‖) := by
    -- Proof comment: the ambient voltage is uniformly bounded by `1`, so the stochastic row
    -- dominates the needed norm series.
    refine Summable.of_nonneg_of_le
      (fun z ↦ by positivity)
      (fun z ↦ by
        calc
          (p y.1 z).toReal * ‖collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z‖
              ≤ (p y.1 z).toReal * 1 := by
                  exact mul_le_mul_of_nonneg_left
                    (collapsedBoundaryVoltageAmbient_norm_le_one
                      (P := P) (X := X) x (A := A) z)
                    ENNReal.toReal_nonneg
          _ = (p y.1 z).toReal := by ring)
      hp_row_summable
  have hkernelValueSummable :
      Summable
        (fun z : E ↦
          (p y.1 z).toReal * collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z) := by
    have hnorm :
        Summable
          (fun z : E ↦
            ‖(p y.1 z).toReal *
                collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z‖) := by
      simpa [norm_mul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using
        hkernelNormSummable
    exact summable_norm_iff.mp hnorm
  have havg :=
    collapsedBoundaryVoltageAmbient_average_eq_visibleRow
      (p := p) (C := C) (P := P) (X := X) x hxA (y := y.1) hy
  rw [integral_discreteMatrixKernel_eq_tsum
    p hWalk.isStochasticMatrix
      (fun z : E ↦ collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z)
      y.1 hkernelNormSummable] at havg
  have hscaled :
      (conductance C y.1).toReal *
          collapsedBoundaryVoltageAmbient (P := P) (X := X) x A y.1 =
        ∑' z : E,
          (C y.1 z).toReal *
            collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z := by
    -- Proof comment: multiply the stochastic averaging identity by the visible-row conductance
    -- and use the random-walk normalization `p = C / conductance`.
    calc
      (conductance C y.1).toReal *
          collapsedBoundaryVoltageAmbient (P := P) (X := X) x A y.1
          =
        (conductance C y.1).toReal *
          ∑' z : E,
            (p y.1 z).toReal *
              collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z := by
                rw [havg]
      _ =
          ∑' z : E,
            (conductance C y.1).toReal *
              ((p y.1 z).toReal *
                collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z) := by
                  rw [← tsum_mul_left]
      _ =
          ∑' z : E,
            ((conductance C y.1).toReal * (p y.1 z).toReal) *
              collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z := by
                refine tsum_congr fun z ↦ ?_
                ring
      _ =
          ∑' z : E,
            (C y.1 z).toReal *
              collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z := by
                refine tsum_congr fun z ↦ ?_
                have hterm :
                    (conductance C y.1).toReal * (p y.1 z).toReal =
                      (C y.1 z).toReal := by
                  rw [hWalk.transition_eq, ENNReal.toReal_div]
                  field_simp [hconductance_toReal_ne_zero]
                rw [hterm]
  have hCrow_ne_top : (∑' z : E, C y.1 z) ≠ ∞ := by
    simpa [conductance] using hconductance_lt_top.ne
  have hCrow_toReal : Summable (fun z : E ↦ (C y.1 z).toReal) :=
    ENNReal.summable_toReal hCrow_ne_top
  have htargetSummable :
      Summable (fun z : E ↦ if z ∈ A then (C y.1 z).toReal else 0) := by
    -- Proof comment: the target-side real row is pointwise bounded by the full real row.
    refine Summable.of_nonneg_of_le
      (fun z ↦ by
        by_cases hz : z ∈ A <;> simp [hz])
      (fun z ↦ by
        by_cases hz : z ∈ A <;> simp [hz])
      hCrow_toReal
  have hvisibleIndicatorSummable :
      Summable
        (fun z : E ↦
          Set.indicator {z : E | z ∉ A}
            (fun z ↦
              (C y.1 z).toReal *
                collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z) z) := by
    have hnorm :
        Summable
          (fun z : E ↦
            ‖Set.indicator {z : E | z ∉ A}
                (fun z ↦
                  (C y.1 z).toReal *
                    collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z) z‖) := by
      refine Summable.of_nonneg_of_le
        (fun z ↦ by positivity)
        (fun z ↦ by
          by_cases hz : z ∉ A
          · calc
              ‖Set.indicator {z : E | z ∉ A}
                  (fun z ↦
                    (C y.1 z).toReal *
                      collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z) z‖
                  =
                ‖(C y.1 z).toReal *
                    collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z‖ := by
                      simp [Set.indicator, hz]
              _ = (C y.1 z).toReal *
                    ‖collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z‖ := by
                      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
              _ ≤ (C y.1 z).toReal * 1 := by
                    exact mul_le_mul_of_nonneg_left
                      (collapsedBoundaryVoltageAmbient_norm_le_one
                        (P := P) (X := X) x (A := A) z)
                      ENNReal.toReal_nonneg
              _ = (C y.1 z).toReal := by ring
          · simp [Set.indicator, hz])
        hCrow_toReal
    exact summable_norm_iff.mp hnorm
  have hvisibleAmbient :
      ∑ z : {z : E // z ∉ A},
          (C y.1 z.1).toReal *
            collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z.1
        =
      ∑' z : E,
        Set.indicator {z : E | z ∉ A}
          (fun z ↦
            (C y.1 z).toReal *
              collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z) z := by
    -- Proof comment: the visible contribution is the subtype row over `Aᶜ`.
    calc
      ∑ z : {z : E // z ∉ A},
          (C y.1 z.1).toReal *
            collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z.1
          =
        ∑' z : {z : E // z ∉ A},
          (C y.1 z.1).toReal *
            collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z.1 := by
              symm
              exact
                tsum_fintype
                  (f := fun z : {z : E // z ∉ A} ↦
                    (C y.1 z.1).toReal *
                      collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z.1)
      _ =
          ∑' z : E,
            Set.indicator {z : E | z ∉ A}
              (fun z ↦
                (C y.1 z).toReal *
                  collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z) z := by
                    exact
                      (tsum_subtype
                        (s := {z : E | z ∉ A})
                        (f := fun z : E ↦
                          (C y.1 z).toReal *
                            collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z))
  have hambientSplit :
      ∑' z : E,
        (C y.1 z).toReal *
          collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z
        =
      ∑ z : {z : E // z ∉ A},
        (C y.1 z.1).toReal *
          collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z.1
        +
      ∑' z : E, if z ∈ A then (C y.1 z).toReal else 0 := by
    -- Proof comment: split the ambient row into the visible `Aᶜ` contribution and the target-side
    -- sink contribution.
    calc
      ∑' z : E,
        (C y.1 z).toReal *
          collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z
          =
        ∑' z : E,
          ((Set.indicator {z : E | z ∉ A}
              (fun z ↦
                (C y.1 z).toReal *
                  collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z) z)
            +
              (if z ∈ A then (C y.1 z).toReal else 0)) := by
                refine tsum_congr fun z ↦ ?_
                by_cases hzA : z ∈ A
                · have hzx : z ≠ x := by
                    intro hzx
                    exact hxA (hzx ▸ hzA)
                  simp [Set.indicator, hzA, hzx, collapsedBoundaryVoltageAmbient]
                · simp [Set.indicator, hzA]
      _ =
          (∑' z : E,
            Set.indicator {z : E | z ∉ A}
              (fun z ↦
                (C y.1 z).toReal *
                  collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z) z)
            +
              ∑' z : E, if z ∈ A then (C y.1 z).toReal else 0 := by
                  rw [Summable.tsum_add hvisibleIndicatorSummable htargetSummable]
      _ =
          ∑ z : {z : E // z ∉ A},
            (C y.1 z.1).toReal *
              collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z.1
            +
              ∑' z : E, if z ∈ A then (C y.1 z).toReal else 0 := by
                  rw [← hvisibleAmbient]
  have hvisibleCollapse :
      ∑ z : {z : E // z ∉ A},
          (C y.1 z.1).toReal *
            collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z.1
        =
      ∑ z : {z : E // z ∉ A},
          (collapseConductance C A (Sum.inl y) (Sum.inl z)).toReal *
            collapsedBoundaryVoltage (P := P) (X := X) x A (Sum.inl z) := by
    -- Proof comment: on visible vertices, the ambient and collapsed voltage owners coincide.
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [collapsedBoundaryVoltageAmbient_eq_visibleValue
      (p := p) (P := P) (X := X) x hxA z]
    simp [collapseConductance]
  calc
    (conductance (collapseConductance C A) (Sum.inl y)).toReal *
        collapsedBoundaryVoltage (P := P) (X := X) x A (Sum.inl y)
        =
      (conductance C y.1).toReal *
        collapsedBoundaryVoltageAmbient (P := P) (X := X) x A y.1 := by
          rw [collapseConductance_conductance_inl (C := C) (A := A) y]
          rw [collapsedBoundaryVoltageAmbient_eq_visibleValue
            (p := p) (P := P) (X := X) x hxA y]
    _ =
        ∑' z : E,
          (C y.1 z).toReal *
            collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z := hscaled
    _ =
        ∑ z : {z : E // z ∉ A},
          (C y.1 z.1).toReal *
            collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z.1
          +
            ∑' z : E, if z ∈ A then (C y.1 z).toReal else 0 := hambientSplit
    _ =
        ∑ z : {z : E // z ∉ A},
          (collapseConductance C A (Sum.inl y) (Sum.inl z)).toReal *
            collapsedBoundaryVoltage (P := P) (X := X) x A (Sum.inl z)
          +
            (collapseConductance C A (Sum.inl y) (Sum.inr ())).toReal *
              collapsedBoundaryVoltage (P := P) (X := X) x A (Sum.inr ()) := by
                rw [hvisibleCollapse]
                rw [cofiniteTargetCollapse_left_sink_toReal (p := p) (C := C) (A := A) y]
                simp [collapsedBoundaryVoltage_sink (P := P) (X := X) x A]
    _ =
        ∑ z : ({z : E // z ∉ A} ⊕ Unit),
          (collapseConductance C A (Sum.inl y) z).toReal *
            collapsedBoundaryVoltage (P := P) (X := X) x A z := by
              rw [Fintype.sum_sum_type]
              simp [collapseConductance]

/-- The source singleton current of the collapsed boundary voltage is
the negative probabilistic boundary term. -/
private theorem collapsedBoundaryVoltage_startNetFlow_eq_neg_boundaryTerm
    {p : E → E → ℝ≥0∞} {C : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsRandomWalkWithWeights p C]
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    (x : E) {A : Set E} [Fintype {y : E // y ∉ A}]
    (hxA : x ∉ A) :
    netFlowOnSet
        (electricalCurrent (collapseConductance C A)
          (collapsedBoundaryVoltage (P := P) (X := X) x A))
        ({Sum.inl ⟨x, hxA⟩} : Set (({y : E // y ∉ A}) ⊕ Unit)) =
      - (conductance C x * escapeToSetProbability P X x A).toReal := by
  classical
  let hWalk : IsRandomWalkWithWeights p C := inferInstance
  let uA : ({y : E // y ∉ A} ⊕ Unit) → ℝ :=
    collapsedBoundaryVoltage (P := P) (X := X) x A
  let xA : {y : E // y ∉ A} := ⟨x, hxA⟩
  have huA_start : uA (Sum.inl xA) = 0 := by
    -- Proof comment: the visible start vertex carries the zero boundary datum.
    simpa [uA, xA] using
      collapsedBoundaryVoltage_start (p := p) (P := P) (X := X) x A hxA
  have huA_sink : uA (Sum.inr ()) = 1 := by
    -- Proof comment: the collapsed sink is normalized to unit voltage.
    simpa [uA] using collapsedBoundaryVoltage_sink (P := P) (X := X) x A
  have hconductance_lt_top : conductance C x < ∞ := hWalk.conductance_lt_top x
  have hconductance_ne_zero : conductance C x ≠ 0 :=
    hWalk.conductance_ne_zero x
  have hconductance_toReal_ne_zero : (conductance C x).toReal ≠ 0 := by
    exact ENNReal.toReal_ne_zero.mpr ⟨hconductance_ne_zero, hconductance_lt_top.ne⟩
  have hp_row_ne_top : (∑' z : E, p x z) ≠ ∞ := by
    rw [hWalk.isStochastic x]
    simp
  have hp_row_summable : Summable (fun z : E ↦ (p x z).toReal) :=
    ENNReal.summable_toReal hp_row_ne_top
  have hkernelNormSummable :
      Summable
        (fun z : E ↦
          (p x z).toReal *
            ‖collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z‖) := by
    -- Proof comment: the same stochastic-row bound controls the start-state averaging series.
    refine Summable.of_nonneg_of_le
      (fun z ↦ by positivity)
      (fun z ↦ by
        calc
          (p x z).toReal * ‖collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z‖
              ≤ (p x z).toReal * 1 := by
                  exact mul_le_mul_of_nonneg_left
                    (collapsedBoundaryVoltageAmbient_norm_le_one
                      (P := P) (X := X) x (A := A) z)
                    ENNReal.toReal_nonneg
          _ = (p x z).toReal := by ring)
      hp_row_summable
  have hkernelValueSummable :
      Summable
        (fun z : E ↦
          (p x z).toReal * collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z) := by
    have hnorm :
        Summable
          (fun z : E ↦
            ‖(p x z).toReal *
                collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z‖) := by
      simpa [norm_mul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using
        hkernelNormSummable
    exact summable_norm_iff.mp hnorm
  have hEscapeAvg :=
    escapeToSetProbability_eq_averageCollapsedBoundaryVoltageAmbient
      (p := p) (C := C) (P := P) (X := X) x hxA
  rw [integral_discreteMatrixKernel_eq_tsum
    p hWalk.isStochasticMatrix
      (fun z : E ↦ collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z)
      x hkernelNormSummable] at hEscapeAvg
  have hscaledBoundary :
      (conductance C x * escapeToSetProbability P X x A).toReal =
        ∑' z : E,
          (C x z).toReal *
            collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z := by
    -- Proof comment: as at an interior visible vertex, multiply the one-step average by the
    -- source conductance and rewrite the transition coefficients as conductance ratios.
    calc
      (conductance C x * escapeToSetProbability P X x A).toReal
          = (conductance C x).toReal * (escapeToSetProbability P X x A).toReal := by
              rw [ENNReal.toReal_mul]
      _ =
          (conductance C x).toReal *
            ∑' z : E,
              (p x z).toReal *
                collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z := by
                  rw [hEscapeAvg]
      _ =
          ∑' z : E,
            (conductance C x).toReal *
              ((p x z).toReal *
                collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z) := by
                  rw [← tsum_mul_left]
      _ =
          ∑' z : E,
            ((conductance C x).toReal * (p x z).toReal) *
              collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z := by
                refine tsum_congr fun z ↦ ?_
                ring
      _ =
          ∑' z : E,
            (C x z).toReal *
              collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z := by
                refine tsum_congr fun z ↦ ?_
                have hterm :
                    (conductance C x).toReal * (p x z).toReal = (C x z).toReal := by
                  rw [hWalk.transition_eq, ENNReal.toReal_div]
                  field_simp [hconductance_toReal_ne_zero]
                rw [hterm]
  have hCrow_ne_top : (∑' z : E, C x z) ≠ ∞ := by
    simpa [conductance] using hconductance_lt_top.ne
  have hCrow_toReal : Summable (fun z : E ↦ (C x z).toReal) :=
    ENNReal.summable_toReal hCrow_ne_top
  have htargetSummable :
      Summable (fun z : E ↦ if z ∈ A then (C x z).toReal else 0) := by
    -- Proof comment: the target-side row sum remains dominated by the full real row from `x`.
    refine Summable.of_nonneg_of_le
      (fun z ↦ by
        by_cases hz : z ∈ A <;> simp [hz])
      (fun z ↦ by
        by_cases hz : z ∈ A <;> simp [hz])
      hCrow_toReal
  have hvisibleAmbient :
      ∑ z : {z : E // z ∉ A},
          (C x z.1).toReal *
            collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z.1
        =
      ∑' z : E,
        Set.indicator {z : E | z ∉ A}
          (fun z ↦
            (C x z).toReal *
              collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z) z := by
    -- Proof comment: the visible part of the start row is the subtype row over `Aᶜ`.
    calc
      ∑ z : {z : E // z ∉ A},
          (C x z.1).toReal *
            collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z.1
          =
        ∑' z : {z : E // z ∉ A},
          (C x z.1).toReal *
            collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z.1 := by
              symm
              exact
                tsum_fintype
                  (f := fun z : {z : E // z ∉ A} ↦
                    (C x z.1).toReal *
                      collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z.1)
      _ =
          ∑' z : E,
            Set.indicator {z : E | z ∉ A}
              (fun z ↦
                (C x z).toReal *
                  collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z) z := by
                    exact
                      (tsum_subtype
                        (s := {z : E | z ∉ A})
                        (f := fun z : E ↦
                          (C x z).toReal *
                            collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z))
  have hvisibleCollapse :
      ∑ z : {z : E // z ∉ A},
          (C x z.1).toReal *
            collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z.1
        =
      ∑ z : {z : E // z ∉ A},
          (collapseConductance C A (Sum.inl xA) (Sum.inl z)).toReal *
            uA (Sum.inl z) := by
    -- Proof comment: on visible vertices, the ambient owner collapses back to the visible
    -- boundary voltage.
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [collapsedBoundaryVoltageAmbient_eq_visibleValue
      (p := p) (P := P) (X := X) x hxA z]
    rfl
  have hvisibleIndicatorSummable :
      Summable
        (fun z : E ↦
          Set.indicator {z : E | z ∉ A}
            (fun z ↦
              (C x z).toReal *
                collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z) z) := by
    have hnorm :
        Summable
          (fun z : E ↦
            ‖Set.indicator {z : E | z ∉ A}
                (fun z ↦
                  (C x z).toReal *
                    collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z) z‖) := by
      refine Summable.of_nonneg_of_le
        (fun z ↦ by positivity)
        (fun z ↦ by
          by_cases hz : z ∉ A
          · calc
              ‖Set.indicator {z : E | z ∉ A}
                  (fun z ↦
                    (C x z).toReal *
                      collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z) z‖
                  =
                ‖(C x z).toReal *
                    collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z‖ := by
                      simp [Set.indicator, hz]
              _ = (C x z).toReal *
                    ‖collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z‖ := by
                      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
              _ ≤ (C x z).toReal * 1 := by
                    exact mul_le_mul_of_nonneg_left
                      (collapsedBoundaryVoltageAmbient_norm_le_one
                        (P := P) (X := X) x (A := A) z)
                      ENNReal.toReal_nonneg
              _ = (C x z).toReal := by ring
          · simp [Set.indicator, hz])
        hCrow_toReal
    exact summable_norm_iff.mp hnorm
  have hboundarySplit :
      (conductance C x * escapeToSetProbability P X x A).toReal
        =
      ∑ z : {z : E // z ∉ A},
        (collapseConductance C A (Sum.inl xA) (Sum.inl z)).toReal * uA (Sum.inl z)
        +
      (collapseConductance C A (Sum.inl xA) (Sum.inr ())).toReal * uA (Sum.inr ()) := by
    -- Proof comment: rewrite the scaled ambient escape term in the same visible-plus-sink normal
    -- form as the collapsed source row.
    calc
      (conductance C x * escapeToSetProbability P X x A).toReal
          =
        ∑' z : E,
          ((Set.indicator {z : E | z ∉ A}
              (fun z ↦
                (C x z).toReal *
                  collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z) z)
            +
              (if z ∈ A then (C x z).toReal else 0)) := by
                rw [hscaledBoundary]
                refine tsum_congr fun z ↦ ?_
                by_cases hzA : z ∈ A
                · have hzx : z ≠ x := by
                    intro hzx
                    exact hxA (hzx ▸ hzA)
                  simp [Set.indicator, hzA, hzx, collapsedBoundaryVoltageAmbient]
                · simp [Set.indicator, hzA]
      _ =
          (∑' z : E,
            Set.indicator {z : E | z ∉ A}
              (fun z ↦
                (C x z).toReal *
                  collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z) z)
            +
              ∑' z : E, if z ∈ A then (C x z).toReal else 0 := by
                  rw [Summable.tsum_add hvisibleIndicatorSummable htargetSummable]
      _ =
          ∑ z : {z : E // z ∉ A},
            (C x z.1).toReal *
              collapsedBoundaryVoltageAmbient (P := P) (X := X) x A z.1
            +
              ∑' z : E, if z ∈ A then (C x z).toReal else 0 := by
                  rw [← hvisibleAmbient]
      _ =
          ∑ z : {z : E // z ∉ A},
            (collapseConductance C A (Sum.inl xA) (Sum.inl z)).toReal * uA (Sum.inl z)
            +
              (collapseConductance C A (Sum.inl xA) (Sum.inr ())).toReal * uA (Sum.inr ()) := by
                  rw [hvisibleCollapse]
                  rw [cofiniteTargetCollapse_left_sink_toReal (p := p) (C := C) (A := A) xA]
                  simp [huA_sink, xA]
  calc
    netFlowOnSet
        (electricalCurrent (collapseConductance C A)
          (collapsedBoundaryVoltage (P := P) (X := X) x A))
        ({Sum.inl ⟨x, hxA⟩} : Set (({y : E // y ∉ A}) ⊕ Unit))
        =
      netFlowAt (electricalCurrent (collapseConductance C A) uA) (Sum.inl xA) := by
          simp [uA, xA, netFlowOnSet]
    _ =
        ∑ z : ({y : E // y ∉ A} ⊕ Unit),
          (collapseConductance C A (Sum.inl xA) z).toReal * (uA (Sum.inl xA) - uA z) := by
            simp [netFlowAt, electricalCurrent]
    _ =
        - (∑ z : {z : E // z ∉ A},
            (collapseConductance C A (Sum.inl xA) (Sum.inl z)).toReal * uA (Sum.inl z)
            +
              (collapseConductance C A (Sum.inl xA) (Sum.inr ())).toReal *
                uA (Sum.inr ())) := by
                  rw [Fintype.sum_sum_type]
                  simp [huA_start, huA_sink]
                  ring
    _ = - (conductance C x * escapeToSetProbability P X x A).toReal := by
          rw [hboundarySplit]

/-- The net flow through the union of two distinct singleton boundary
vertices is the sum of their individual net flows. -/
private theorem netFlowOnSet_union_singletons
    {α : Type*} [Fintype α]
    (I : α → α → ℝ) (a b : α) (hab : a ≠ b) :
    netFlowOnSet I ({a} ∪ {b} : Set α) = netFlowAt I a + netFlowAt I b := by
  classical
  -- Proof comment: work with the canonical subtype owner of the two-point boundary and identify
  -- its `Finset.univ` with the explicit doubleton `{a, b}` inside that subtype.
  set S : Set α := ({a} ∪ {b} : Set α)
  let aS : S := ⟨a, by simp [S]⟩
  let bS : S := ⟨b, by simp [S]⟩
  have habS : aS ≠ bS := by
    intro h
    apply hab
    exact congrArg Subtype.val h
  have huniv :
      @Finset.univ S (@Subtype.fintype α (Membership.mem S)
        (fun x ↦ Classical.propDecidable (x ∈ S)) inferInstance) = {aS, bS} := by
    -- Proof comment: every point of the boundary subtype is either `a` or `b`.
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hx : x.1 = a ∨ x.1 = b := by
      have hxmem : x.1 ∈ S := x.2
      simpa [S, or_comm] using hxmem
    rcases hx with hxa | hxb
    · left
      apply Subtype.ext
      simpa [aS] using hxa
    · right
      apply Subtype.ext
      simpa [bS] using hxb
  rw [show netFlowOnSet I ({a} ∪ {b} : Set α) = netFlowOnSet I S by simp [S]]
  rw [netFlowOnSet_def]
  change
    Finset.sum
      (@Finset.univ S (@Subtype.fintype α (Membership.mem S)
        (fun x ↦ Classical.propDecidable (x ∈ S)) inferInstance))
      (fun x ↦ netFlowAt I x) = netFlowAt I a + netFlowAt I b
  rw [huniv]
  simp [habS, aS, bS]

/-- The sink current of the collapsed boundary voltage equals the
probabilistic boundary term `conductance C x * escapeToSetProbability P X x A`. -/
private theorem collapsedBoundaryVoltage_sinkNetFlow_eq_boundaryTerm
    {p : E → E → ℝ≥0∞} {C : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsRandomWalkWithWeights p C]
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    (x : E) {A : Set E} [Fintype {y : E // y ∉ A}]
    (hAfinite : Aᶜ.Finite) (hxA : x ∉ A) :
    netFlowOnSet
        (electricalCurrent (collapseConductance C A)
          (collapsedBoundaryVoltage (P := P) (X := X) x A))
        ({Sum.inr ()} : Set (({y : E // y ∉ A}) ⊕ Unit)) =
      (conductance C x * escapeToSetProbability P X x A).toReal := by
  classical
  let uA : ({y : E // y ∉ A} ⊕ Unit) → ℝ :=
    collapsedBoundaryVoltage (P := P) (X := X) x A
  let xA : {y : E // y ∉ A} := ⟨x, hxA⟩
  let A0 : Set (({y : E // y ∉ A}) ⊕ Unit) := {Sum.inl xA}
  let A1 : Set (({y : E // y ∉ A}) ⊕ Unit) := {Sum.inr ()}
  have hPotential :
      IsElectricalPotential (collapseConductance C A) (A0 ∪ A1) uA := by
    -- Proof comment: the weighted row identities close Kirchhoff's law at every visible interior
    -- vertex of the collapsed network.
    exact
      cofiniteTargetCollapse_isElectricalPotential_of_weightedSum
        (p := p) (C := C) x hAfinite hxA (u := uA) fun y hyx ↦ by
          simpa [uA] using
            collapsedBoundaryVoltage_weightedRow
              (p := p) (C := C) (P := P) (X := X) x hxA y hyx
  have hBoundaryFlowZero :
      netFlowOnSet (electricalCurrent (collapseConductance C A) uA) (A0 ∪ A1) = 0 := by
    -- Proof comment: an electrical potential is a flow outside the boundary, so the total
    -- boundary current vanishes.
    exact
      IsFlowOutside.netFlowOnSet_eq_zero
        (show IsFlowOutside (A0 ∪ A1)
          (electricalCurrent (collapseConductance C A) uA) from hPotential)
  have hStart :
      netFlowOnSet (electricalCurrent (collapseConductance C A) uA) A0
        =
      - (conductance C x * escapeToSetProbability P X x A).toReal := by
    -- Proof comment: the source singleton current is the negative of the probabilistic boundary
    -- term.
    simpa [A0, uA] using
      collapsedBoundaryVoltage_startNetFlow_eq_neg_boundaryTerm
        (p := p) (C := C) (P := P) (X := X) x hxA
  have hBoundarySplit :
      netFlowOnSet (electricalCurrent (collapseConductance C A) uA) (A0 ∪ A1) =
        netFlowOnSet (electricalCurrent (collapseConductance C A) uA) A0 +
          netFlowOnSet (electricalCurrent (collapseConductance C A) uA) A1 := by
    -- Proof comment: the boundary is the disjoint union of the start singleton and the sink
    -- singleton, so we reindex the union as the sum type `A0 ⊕ A1` and then evaluate the two
    -- singleton contributions separately.
    let I : ({y : E // y ∉ A} ⊕ Unit) → ({y : E // y ∉ A} ⊕ Unit) → ℝ :=
      electricalCurrent (collapseConductance C A) uA
    have hdisj : Disjoint A0 A1 := by
      rw [Set.disjoint_left]
      intro z hz0 hz1
      simp [A0, A1] at hz0 hz1
      cases hz0
      cases hz1
    have hA0sum :
        netFlowOnSet I A0 = netFlowAt I (Sum.inl xA) := by
      simp [netFlowOnSet_def, A0]
    have hA1sum :
        netFlowOnSet I A1 = netFlowAt I (Sum.inr ()) := by
      simp [netFlowOnSet_def, A1]
    have hUnionSum :
        netFlowOnSet I (A0 ∪ A1) = netFlowAt I (Sum.inl xA) + netFlowAt I (Sum.inr ()) := by
      -- Proof comment: use the owner-stable two-singleton formula to evaluate the total boundary
      -- flow without switching between equivalent subtype owners.
      simpa [A0, A1] using
        (netFlowOnSet_union_singletons I (Sum.inl xA) (Sum.inr ()) (by simp))
    rw [hUnionSum, hA0sum, hA1sum]
  have hSink :
      netFlowOnSet (electricalCurrent (collapseConductance C A) uA) A1 =
        (conductance C x * escapeToSetProbability P X x A).toReal := by
    -- Proof comment: the zero total boundary flow and the already computed start contribution
    -- force the sink contribution to be the positive boundary term.
    rw [hBoundarySplit] at hBoundaryFlowZero
    linarith [hStart, hBoundaryFlowZero]
  simpa [netFlowOnSet_def, A1, uA] using hSink

/-- For a realized weighted walk and a cofinite target avoiding the start, the outgoing
conductance times the escape probability equals the effective conductance of the collapsed
network with zero voltage at the start and unit voltage at the sink. -/
theorem escapeConductance_eq_collapsedEffectiveConductance
    {p : E → E → ℝ≥0∞} {C : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsRandomWalkWithWeights p C]
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    (x : E) {A : Set E}
    (hAfinite : Aᶜ.Finite) (hxA : x ∉ A) :
    conductance C x * escapeToSetProbability P X x A =
      ENNReal.ofReal
        (_root_.ProbabilityTheory.Dirichlet.effectiveConductance (collapseConductance C A)
          ({Sum.inl ⟨x, hxA⟩} : Set ({y : E // y ∉ A} ⊕ Unit)) ({Sum.inr ()})) := by
  classical
  -- Local instance justification (proof-local temporary data): The finite network argument needs an enumeration available only from the finite complement witness.
  letI : Fintype {y : E // y ∉ A} := hAfinite.fintype
  let uA : ({y : E // y ∉ A} ⊕ Unit) → ℝ :=
    collapsedBoundaryVoltage (P := P) (X := X) x A
  have huA_start : uA (Sum.inl ⟨x, hxA⟩) = 0 := by
    -- Proof comment: the visible start vertex is the zero boundary datum of the collapsed
    -- Dirichlet problem.
    simpa [uA] using collapsedBoundaryVoltage_start (p := p) (P := P) (X := X) x A hxA
  have huA_sink : uA (Sum.inr ()) = 1 := by
    -- Proof comment: the sink is normalized to unit voltage.
    simpa [uA] using collapsedBoundaryVoltage_sink (P := P) (X := X) x A
  let A0 : Set (({y : E // y ∉ A}) ⊕ Unit) := {Sum.inl ⟨x, hxA⟩}
  let A1 : Set (({y : E // y ∉ A}) ⊕ Unit) := {Sum.inr ()}
  have hA0 : A0.Nonempty := ⟨Sum.inl ⟨x, hxA⟩, by simp [A0]⟩
  have hA1 : A1.Nonempty := ⟨Sum.inr (), by simp [A1]⟩
  have hdisj : Disjoint A0 A1 := by
    -- Proof comment: the visible start vertex and the sink are distinct vertices of the collapsed
    -- carrier.
    rw [Set.disjoint_singleton_right]
    simp [A0, A1]
  have hBoundarySet :
      ({Sum.inl ⟨x, hxA⟩, Sum.inr ()} : Set (({y : E // y ∉ A}) ⊕ Unit)) = A0 ∪ A1 := by
    -- Proof comment: the two-point boundary used by the electrical-potential helper is exactly
    -- the union of the source singleton and the sink singleton.
    ext a
    cases a <;> simp [A0, A1]
  have hPotential :
      IsElectricalPotential (collapseConductance C A) (A0 ∪ A1) uA := by
    -- Proof comment: the weighted row identity on each visible interior vertex turns the
    -- collapsed boundary-hit voltage into an electrical potential outside `{x, sink}`.
    rw [← hBoundarySet]
    exact
      (cofiniteTargetCollapse_isElectricalPotential_of_weightedSum
        (p := p) (C := C) x hAfinite hxA (u := uA) fun y hyx ↦ by
          simpa [uA] using
            collapsedBoundaryVoltage_weightedRow
              (p := p) (C := C) (P := P) (X := X) x hxA y hyx)
  have huA_zero : Set.EqOn uA (fun _ : (({y : E // y ∉ A}) ⊕ Unit) ↦ 0) A0 := by
    -- Proof comment: on the source singleton, the collapsed voltage is already normalized to `0`.
    intro a ha
    have ha' : a = Sum.inl ⟨x, hxA⟩ := by
      simpa [A0] using ha
    subst ha'
    exact huA_start
  have huA_one : Set.EqOn uA (fun _ : (({y : E // y ∉ A}) ⊕ Unit) ↦ 1) A1 := by
    -- Proof comment: on the sink singleton, the collapsed voltage is the unit boundary datum.
    intro a ha
    have ha' : a = Sum.inr () := by
      simpa [A1] using ha
    subst ha'
    exact huA_sink
  have hEff :
      _root_.ProbabilityTheory.Dirichlet.effectiveConductance (collapseConductance C A) A0 A1 =
        netFlowOnSet (electricalCurrent (collapseConductance C A) uA) A1 := by
    -- Proof comment: The Dirichlet principle identifies the finite effective conductance with the
    -- boundary current of any unit-voltage electrical potential.
    exact
      _root_.ProbabilityTheory.Dirichlet.effectiveConductance_eq_netFlowOnSet
        hA0 hA1 hdisj hPotential huA_zero huA_one
  have hEscape_le_one : escapeToSetProbability P X x A ≤ 1 := by
    -- Proof comment: the escape-to-set event is measured under a probability measure.
    rw [escapeToSetProbability_def]
    exact prob_le_one
  have hEscape_ne_top : escapeToSetProbability P X x A ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt hEscape_le_one ENNReal.one_lt_top)
  have hBoundary_ne_top :
      conductance C x * escapeToSetProbability P X x A ≠ ∞ := by
    exact
      ENNReal.mul_ne_top
        (IsRandomWalkWithWeights.conductance_lt_top
          (h := (inferInstance : IsRandomWalkWithWeights p C)) x).ne
        hEscape_ne_top
  -- Proof comment: convert the boundary current formula back to `ENNReal` after identifying the
  -- sink current with the probabilistic boundary term.
  calc
    conductance C x * escapeToSetProbability P X x A
        = ENNReal.ofReal
            ((conductance C x * escapeToSetProbability P X x A).toReal) := by
              exact (ENNReal.ofReal_toReal hBoundary_ne_top).symm
    _ = ENNReal.ofReal
          (netFlowOnSet (electricalCurrent (collapseConductance C A) uA) A1) := by
            rw [← collapsedBoundaryVoltage_sinkNetFlow_eq_boundaryTerm
              (p := p) (C := C) (P := P) (X := X) x hAfinite hxA]
    _ = ENNReal.ofReal (_root_.ProbabilityTheory.Dirichlet.effectiveConductance (collapseConductance C A) A0 A1) := by
          rw [hEff]
    _ = ENNReal.ofReal
          (_root_.ProbabilityTheory.Dirichlet.effectiveConductance (collapseConductance C A)
            ({Sum.inl ⟨x, hxA⟩} : Set ({y : E // y ∉ A} ⊕ Unit)) ({Sum.inr ()})) := by
              rfl

end ProbabilityTheory

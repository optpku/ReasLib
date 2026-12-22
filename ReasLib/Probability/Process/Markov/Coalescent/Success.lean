/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Markov.Coalescent
public import ReasLib.Probability.Kernel.Reachability
import ReasLib.Probability.Kernel.Parallel
import ReasLib.Probability.Process.Filtration
import ReasLib.Probability.Process.Markov.Communication
import ReasLib.Probability.Process.Markov.Irreducibility
import ReasLib.Probability.Process.Markov.OneStep
import ReasLib.Probability.Process.Markov.PathLaw
import ReasLib.Probability.Process.Markov.ReturnCycle
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Success of the independent coalescent coupling

For an irreducible, aperiodic chain on a countable state space with an
invariant probability measure, the independent coalescent coupling is
successful. The coordinates evolve independently until they meet and move
together thereafter. The proof identifies the coalescent's disagreement
probability with the independent pair's probability of avoiding the
diagonal through the given time. That probability tends to zero from
every starting pair.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 18.
-/

open Filter MeasureTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

universe u v

namespace ProbabilityTheory.Coalescent

variable {E : Type u} [MeasurableSpace E] [DiscreteMeasurableSpace E] [Countable E]
variable {Ω : Type v} [MeasurableSpace Ω]

/-- The independent product-pair matrix evolves two coordinates by
independent `p`-steps. -/
private def independentProductPairMatrix (p : E → E → ℝ≥0∞) :
    E × E → E × E → ℝ≥0∞
  | (x₁, y₁), (x₂, y₂) => p x₁ x₂ * p y₁ y₂

/-- The diagonal-absorbed product-pair matrix freezes every diagonal
state and otherwise follows the free independent product-pair step. -/
private def independentProductPairAbsorbDiagonalMatrix (p : E → E → ℝ≥0∞) :
    E × E → E × E → ℝ≥0∞ :=
  let _ : DecidableEq E := Classical.decEq E
  fun s t ↦
    if s.1 = s.2 then
      if t = s then 1 else 0
    else
      independentProductPairMatrix p s t

/-- Bounded diagonal-avoidance with a prescribed endpoint records that
the pair chain stays off the diagonal through time `n` and ends at `w`. -/
private def avoidDiagonalUntilWithEndpoint {Ω' : Type*}
    (X : ℕ → Ω' → E × E) (n : ℕ) (w : E × E) : Set Ω' :=
  {ω | X n ω = w ∧ ∀ m ≤ n, (X m ω).1 ≠ (X m ω).2}

/-- The bounded endpoint-refined diagonal-avoidance event is measurable
with respect to the time-`n` history filtration. -/
private lemma avoidDiagonalUntilWithEndpoint_measurableSet
    {Ω' : Type*} [MeasurableSpace Ω'] {X : ℕ → Ω' → E × E}
    (n : ℕ) (w : E × E) :
    MeasurableSet[generatedFiltrationSpace X n] (avoidDiagonalUntilWithEndpoint X n w) := by
  have hState :
      MeasurableSet[generatedFiltrationSpace X n] {ω | X n ω = w} := by
    have hXn : Measurable[generatedFiltrationSpace X n] (X n) := by
      exact Measurable.of_comap_le <| present_le_generatedFiltrationSpace X n
    rw [show ({ω | X n ω = w} : Set Ω') = X n ⁻¹' ({w} : Set (E × E)) by
      ext ω
      simp]
    exact hXn (measurableSet_singleton w)
  have hAvoid :
      MeasurableSet[generatedFiltrationSpace X n] {ω | ∀ m ≤ n, (X m ω).1 ≠ (X m ω).2} := by
    have hrepr :
        {ω | ∀ m ≤ n, (X m ω).1 ≠ (X m ω).2} =
          ⋂ m : ℕ, if m ≤ n then {ω | (X m ω).1 ≠ (X m ω).2} else Set.univ := by
      ext ω
      simp
    rw [hrepr]
    refine MeasurableSet.iInter fun m ↦ ?_
    by_cases hm : m ≤ n
    · have hXm : Measurable[generatedFiltrationSpace X n] (X m) := by
        exact Measurable.of_comap_le <|
          (present_le_generatedFiltrationSpace X m).trans (generatedFiltrationSpace_mono X hm)
      have hDiag : MeasurableSet {s : E × E | s.1 = s.2} := by
        exact MeasurableSet.of_discrete
      have hEq :
          ({ω : Ω' | (X m ω).1 ≠ (X m ω).2} : Set Ω') =
            (X m ⁻¹' ({s : E × E | s.1 = s.2} : Set (E × E)))ᶜ := by
        ext ω
        simp
      rw [hEq]
      simpa [hm] using (hXm hDiag).compl
    · simp [hm]
  -- Proof comment: the endpoint event and the bounded diagonal-avoidance event are both
  -- determined by the time-`n` history, so their intersection is history measurable.
  change
    MeasurableSet[generatedFiltrationSpace X n]
      ({ω : Ω' | X n ω = w} ∩ {ω | ∀ m ≤ n, (X m ω).1 ≠ (X m ω).2})
  exact hState.inter hAvoid

omit [MeasurableSpace E] [DiscreteMeasurableSpace E] [Countable E] in
/-- If the prescribed endpoint is diagonal, then bounded diagonal
avoidance with that endpoint is impossible. -/
private lemma avoidDiagonalUntilWithEndpoint_eq_empty_of_diag
    {Ω' : Type*} {X : ℕ → Ω' → E × E}
    (n : ℕ) {w : E × E} (hw : w.1 = w.2) :
    avoidDiagonalUntilWithEndpoint X n w = (∅ : Set Ω') := by
  ext ω
  constructor
  · intro hω
    exact False.elim <| (hω.2 n le_rfl) (by simpa [hω.1] using hw)
  · simp [avoidDiagonalUntilWithEndpoint]

/-- A probability measure on a countable discrete state space charges
some singleton positively. -/
private lemma exists_singletonMass_pos (μ : ProbabilityMeasure E) :
    ∃ x : E, 0 < (μ : Measure E) ({x} : Set E) := by
  -- Proof comment: if every singleton had mass `0`, the countable singleton decomposition of
  -- `Set.univ` would force the total mass of `μ` to vanish.
  by_contra hmass
  have hzero : ∀ x : E, (μ : Measure E) ({x} : Set E) = 0 := by
    intro x
    by_contra hx
    exact hmass ⟨x, bot_lt_iff_ne_bot.mpr hx⟩
  have huniv_zero : (μ : Measure E) Set.univ = 0 := by
    calc
      (μ : Measure E) Set.univ = ∑' x : E, (μ : Measure E) ({x} : Set E) := by
        symm
        simpa using
          (μ : Measure E).tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
      _ = 0 := by
        rw [ENNReal.tsum_eq_zero]
        exact hzero
  have hone : (1 : ℝ≥0∞) = 0 := by
    simp at huniv_zero
  exact one_ne_zero hone

/-- The self-product of a probability measure on a countable discrete state space charges
a diagonal singleton. -/
private lemma exists_pos_diagonalSingletonMass_prod
    (π : ProbabilityMeasure E) :
    ∃ x₀ : E, 0 < (((π : Measure E).prod π) ({(x₀, x₀)} : Set (E × E))) := by
  obtain ⟨x₀, hx₀⟩ := exists_singletonMass_pos π
  refine ⟨x₀, ?_⟩
  -- Proof comment: the diagonal singleton is the product of the same positive singleton mass with
  -- itself.
  calc
    0 < (π : Measure E) ({x₀} : Set E) * (π : Measure E) ({x₀} : Set E) := by
          exact ENNReal.mul_pos hx₀.ne' hx₀.ne'
    _ = (((π : Measure E).prod π) ({(x₀, x₀)} : Set (E × E))) := by
          have hprod :
              (((π : Measure E).prod π) ({(x₀, x₀)} : Set (E × E))) =
                (π : Measure E) ({x₀} : Set E) * (π : Measure E) ({x₀} : Set E) := by
            simpa [Set.singleton_prod_singleton] using
              (Measure.prod_prod (μ := (π : Measure E)) (ν := (π : Measure E))
                ({x₀} : Set E) ({x₀} : Set E))
          exact hprod.symm

omit [MeasurableSpace E] [DiscreteMeasurableSpace E] [Countable E] in
/-- The free product-pair matrix is stochastic whenever the base
matrix is stochastic. -/
private theorem independentProductPairMatrix_isStochastic
    {p : E → E → ℝ≥0∞} (hp : IsStochasticMatrix p) :
    IsStochasticMatrix (independentProductPairMatrix p) := by
  intro s
  rcases s with ⟨x, y⟩
  -- Proof comment: the free pair row is the product of the two base rows, so its total mass
  -- factors into the two one-dimensional row sums.
  calc
    ∑' t : E × E, independentProductPairMatrix p (x, y) t
        = ∑' z : E, ∑' w : E, independentProductPairMatrix p (x, y) (z, w) := by
            simpa using
              (ENNReal.tsum_prod'
                (f := fun t : E × E ↦ independentProductPairMatrix p (x, y) t))
    _ = ∑' z : E, ∑' w : E, p x z * p y w := by
          rfl
    _ = ∑' z : E, p x z * ∑' w : E, p y w := by
          refine tsum_congr fun z ↦ ?_
          rw [ENNReal.tsum_mul_left]
    _ = ∑' z : E, p x z * 1 := by
          simp [hp y]
    _ = (∑' z : E, p x z) * 1 := by
          rw [ENNReal.tsum_mul_right]
    _ = 1 := by
          simp [hp x]

omit [MeasurableSpace E] [DiscreteMeasurableSpace E] [Countable E] in
/-- Absorbing the diagonal preserves stochasticity of the free
product-pair matrix. -/
private theorem independentProductPairAbsorbDiagonalMatrix_isStochastic
    {p : E → E → ℝ≥0∞} (hp : IsStochasticMatrix p) :
    IsStochasticMatrix (independentProductPairAbsorbDiagonalMatrix p) := by
  classical
  intro s
  by_cases hs : s.1 = s.2
  · rw [tsum_eq_single s]
    · simp [independentProductPairAbsorbDiagonalMatrix, hs]
    · intro t ht
      simp [independentProductPairAbsorbDiagonalMatrix, hs, ht]
  · simp [independentProductPairAbsorbDiagonalMatrix, hs,
      independentProductPairMatrix_isStochastic (p := p) hp s]

/-- The free product-pair matrix kernel is the parallel composition of
the two base kernels. -/
private lemma discreteMatrixKernel_independentProductPairMatrix_eq_parallel
    {p : E → E → ℝ≥0∞} [hMarkov : IsMarkovKernel (discreteMatrixKernel p)] :
    discreteMatrixKernel (independentProductPairMatrix p) =
      discreteMatrixKernel p ∥ₖ discreteMatrixKernel p := by
  refine Kernel.ext fun a ↦ ?_
  rcases a with ⟨x, y⟩
  refine Measure.ext_of_singleton ?_
  intro b
  rcases b with ⟨z, w⟩
  -- Proof comment: on singleton targets, both kernels evaluate to the same product of the two
  -- one-dimensional singleton masses.
  have hsingleton :
      ({((z, w) : E × E)} : Set (E × E)) = ({z} : Set E) ×ˢ ({w} : Set E) := by
    ext t
    simp
  rw [discreteMatrixKernel_apply_singleton, hsingleton, Kernel.parallelComp_apply_prod,
    discreteMatrixKernel_apply_singleton, discreteMatrixKernel_apply_singleton]
  rfl

section IndependentProductPairAvoidance

variable {Ωq : Type*} [MeasurableSpace Ωq]
variable {p : E → E → ℝ≥0∞}
variable {Pq : E × E → ProbabilityMeasure Ωq}
variable {Xq : ℕ → Ωq → E × E}
variable [hqReal : IsMarkovProcessRealization
  (fun n : ℕ ↦ discreteMatrixKernel (independentProductPairMatrix p) ^ n) Pq Xq]

/-- Bounded diagonal avoidance with an off-diagonal endpoint equals the
corresponding singleton mass of the absorbed free product-pair chain. -/
private theorem freeAvoidDiagonalEndpointProb_eq_absorbedDiagonalEndpointMass
    (_hp : IsStochasticMatrix p) :
    ∀ n : ℕ, ∀ a : E × E, ∀ {w : E × E}, w.1 ≠ w.2 →
      (Pq a : Measure Ωq) (avoidDiagonalUntilWithEndpoint Xq n w) =
        ((discreteMatrixKernel (independentProductPairAbsorbDiagonalMatrix p) ^ n) a)
          ({w} : Set (E × E)) := by
  let κAbs : Kernel (E × E) (E × E) :=
    discreteMatrixKernel (independentProductPairAbsorbDiagonalMatrix p)
  let hqreal :
      IsMarkovProcessRealization
        (fun n : ℕ ↦ discreteMatrixKernel (independentProductPairMatrix p) ^ n) Pq Xq :=
    inferInstance
  intro n
  induction n with
  | zero =>
      intro a w hw
      have hset :
          avoidDiagonalUntilWithEndpoint Xq 0 w = {ω | Xq 0 ω = w} := by
        ext ω
        constructor
        · intro hω
          exact hω.1
        · intro hω
          refine ⟨hω, ?_⟩
          intro m hm
          have hmzero : m = 0 := Nat.eq_zero_of_le_zero hm
          subst hmzero
          cases hω
          exact hw
      -- Proof comment: at time `0`, the endpoint already forces diagonal avoidance.
      rw [hset]
      rw [show ({ω | Xq 0 ω = w} : Set Ωq) = Xq 0 ⁻¹' ({w} : Set (E × E)) by
        ext ω
        simp]
      rw [← Measure.map_apply (hqreal.measurable_process 0) (measurableSet_singleton w)]
      rw [hqreal.transition_eq a 0]
      simp
  | succ n ih =>
      intro a w hw
      let μ : Measure Ωq := (Pq a : Measure Ωq)
      have hUnion :
          avoidDiagonalUntilWithEndpoint Xq (n + 1) w =
            ⋃ c : E × E, avoidDiagonalUntilWithEndpoint Xq n c ∩ {ω | Xq (n + 1) ω = w} := by
          ext ω
          constructor
          · intro hω
            refine Set.mem_iUnion.2 ⟨Xq n ω, ?_⟩
            refine ⟨?_, hω.1⟩
            refine ⟨rfl, ?_⟩
            intro m hm
            exact hω.2 m (Nat.le_trans hm (Nat.le_succ _))
          · intro hω
            rcases Set.mem_iUnion.1 hω with ⟨c, hcω⟩
            refine ⟨hcω.2, ?_⟩
            intro m hm
            rcases Nat.eq_or_lt_of_le hm with rfl | hm_lt
            · cases hcω.2
              exact hw
            · exact hcω.1.2 m (Nat.le_of_lt_succ hm_lt)
      have hPairwise :
          Pairwise fun c d : E × E ↦
            Disjoint
              (avoidDiagonalUntilWithEndpoint Xq n c ∩ {ω | Xq (n + 1) ω = w})
              (avoidDiagonalUntilWithEndpoint Xq n d ∩ {ω | Xq (n + 1) ω = w}) := by
          intro c d hcd
          refine Set.disjoint_left.2 ?_
          intro ω hc hd
          apply hcd
          exact hc.1.1.symm.trans hd.1.1
      have hMeas :
          ∀ c : E × E,
            MeasurableSet
              (avoidDiagonalUntilWithEndpoint Xq n c ∩ {ω | Xq (n + 1) ω = w}) := by
          intro c
          have hAvoid :
              MeasurableSet (avoidDiagonalUntilWithEndpoint Xq n c) := by
            have hAvoid_hist :
                MeasurableSet[generatedFiltrationSpace Xq n]
                  (avoidDiagonalUntilWithEndpoint Xq n c) :=
              avoidDiagonalUntilWithEndpoint_measurableSet (X := Xq) n c
            exact
              (generatedFiltrationSpace_le_ambient Xq hqreal.measurable_process n) _
                hAvoid_hist
          have hState :
              MeasurableSet ({ω | Xq (n + 1) ω = w} : Set Ωq) := by
            rw [show ({ω | Xq (n + 1) ω = w} : Set Ωq) =
                Xq (n + 1) ⁻¹' ({w} : Set (E × E)) by
              ext ω
              simp]
            exact (hqreal.measurable_process (n + 1)) (measurableSet_singleton w)
          exact hAvoid.inter hState
      -- Proof comment: decompose by the time-`n` endpoint, factor each history slice through the
      -- free one-step row, and replace that row by the absorbed row away from the diagonal.
      calc
        μ (avoidDiagonalUntilWithEndpoint Xq (n + 1) w) =
            ∑' c : E × E,
              μ (avoidDiagonalUntilWithEndpoint Xq n c ∩ {ω | Xq (n + 1) ω = w}) := by
                rw [hUnion]
                exact MeasureTheory.measure_iUnion hPairwise hMeas
        _ =
            ∑' c : E × E,
              (discreteMatrixKernel (independentProductPairAbsorbDiagonalMatrix p) c
                  ({w} : Set (E × E))) *
                ((κAbs ^ n) a) ({c} : Set (E × E)) := by
                  refine tsum_congr fun c ↦ ?_
                  by_cases hc : c.1 ≠ c.2
                  · have hAvoid_meas :
                        MeasurableSet (avoidDiagonalUntilWithEndpoint Xq n c) := by
                      have hAvoid_hist :
                          MeasurableSet[generatedFiltrationSpace Xq n]
                            (avoidDiagonalUntilWithEndpoint Xq n c) :=
                        avoidDiagonalUntilWithEndpoint_measurableSet (X := Xq) n c
                      exact
                        (generatedFiltrationSpace_le_ambient Xq hqreal.measurable_process n) _
                          hAvoid_hist
                    have hAvoid_hist :
                        MeasurableSet[generatedFiltrationSpace Xq n]
                          (avoidDiagonalUntilWithEndpoint Xq n c) :=
                      avoidDiagonalUntilWithEndpoint_measurableSet (X := Xq) n c
                    have hAvoid_state :
                        ∀ ⦃ω : Ωq⦄, ω ∈ avoidDiagonalUntilWithEndpoint Xq n c → Xq n ω = c := by
                      intro ω hω
                      exact hω.1
                    have hfactor := IsMarkovProcessRealization.measure_inter_eq_mul_of_state
                      (κ := discreteMatrixKernel (independentProductPairMatrix p))
                      (P := Pq) (X := Xq) a c n 1 (avoidDiagonalUntilWithEndpoint Xq n c)
                      (measurableSet_singleton w) hAvoid_meas hAvoid_hist hAvoid_state
                    rw [show ({ω | Xq (n + 1) ω = w} : Set Ωq) =
                          Xq (n + 1) ⁻¹' ({w} : Set (E × E)) by ext ω; simp,
                      hfactor, pow_one]
                    rw [discreteMatrixKernel_apply_singleton, discreteMatrixKernel_apply_singleton]
                    have hmass := ih a (w := c) hc
                    simpa [independentProductPairAbsorbDiagonalMatrix, independentProductPairMatrix,
                      κAbs, hc, mul_assoc, mul_left_comm, mul_comm] using!
                      congrArg (fun t ↦ independentProductPairMatrix p c w * t) hmass
                  · have hcdiag : c.1 = c.2 := by
                      simpa using hc
                    rw [avoidDiagonalUntilWithEndpoint_eq_empty_of_diag (X := Xq) n hcdiag]
                    have hcw : w ≠ c := by
                      intro hEq
                      apply hw
                      simpa [hEq] using hcdiag
                    have hstep_zero :
                        discreteMatrixKernel (independentProductPairAbsorbDiagonalMatrix p) c
                          ({w} : Set (E × E)) = 0 := by
                      rw [discreteMatrixKernel_apply_singleton]
                      simp [independentProductPairAbsorbDiagonalMatrix, hcdiag, hcw]
                    rw [hstep_zero]
                    simp
        _ = ((κAbs ^ (n + 1)) a) ({w} : Set (E × E)) := by
              rw [Kernel.pow_succ_apply_eq_lintegral κAbs n a (measurableSet_singleton w)]
              rw [MeasureTheory.lintegral_countable']

/-- The absorbed free product-pair chain's off-diagonal mass is exactly
the bounded diagonal-avoidance probability of the free product-pair chain. -/
private theorem absorbedPair_offDiagonalMass_eq_avoidanceProb
    (hp : IsStochasticMatrix p) (a : E × E) (n : ℕ) :
    ((discreteMatrixKernel (independentProductPairAbsorbDiagonalMatrix p) ^ n) a)
        {s : E × E | s.1 ≠ s.2} =
      (Pq a : Measure Ωq) {ω | ∀ m ≤ n, (Xq m ω).1 ≠ (Xq m ω).2} := by
  let κAbs : Kernel (E × E) (E × E) :=
    discreteMatrixKernel (independentProductPairAbsorbDiagonalMatrix p)
  let offDiag : Set (E × E) := {s : E × E | s.1 ≠ s.2}
  let μ : Measure Ωq := (Pq a : Measure Ωq)
  let hqreal :
      IsMarkovProcessRealization
        (fun n : ℕ ↦ discreteMatrixKernel (independentProductPairMatrix p) ^ n) Pq Xq :=
    inferInstance
  have hMass :
      ((κAbs ^ n) a) offDiag =
        ∑' w : {u : E × E // u ∈ offDiag},
          ((κAbs ^ n) a) ({(w : E × E)} : Set (E × E)) := by
    calc
      ((κAbs ^ n) a) offDiag =
          ∑' w : E × E,
            offDiag.indicator (fun w ↦ ((κAbs ^ n) a) ({w} : Set (E × E))) w := by
                simpa using
                  (Measure.tsum_indicator_apply_singleton ((κAbs ^ n) a) offDiag
                    (show MeasurableSet offDiag from MeasurableSet.of_discrete)).symm
      _ =
          ∑' w : {u : E × E // u ∈ offDiag},
            ((κAbs ^ n) a) ({(w : E × E)} : Set (E × E)) := by
              rw [← tsum_subtype offDiag
                (fun w : E × E ↦ ((κAbs ^ n) a) ({w} : Set (E × E)))]
  have hUnion :
      {ω | ∀ m ≤ n, (Xq m ω).1 ≠ (Xq m ω).2} =
        ⋃ w : {u : E × E // u ∈ offDiag}, avoidDiagonalUntilWithEndpoint Xq n w := by
    ext ω
    constructor
    · intro hω
      refine Set.mem_iUnion.2 ⟨⟨Xq n ω, hω n le_rfl⟩, ?_⟩
      exact ⟨rfl, hω⟩
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨w, hw⟩
      exact hw.2
  have hAvoid :
      μ {ω | ∀ m ≤ n, (Xq m ω).1 ≠ (Xq m ω).2} =
        ∑' w : {u : E × E // u ∈ offDiag}, μ (avoidDiagonalUntilWithEndpoint Xq n w) := by
    rw [hUnion]
    refine MeasureTheory.measure_iUnion ?_ ?_
    · intro w₁ w₂ hw
      refine Set.disjoint_left.2 ?_
      intro ω h₁ h₂
      apply hw
      exact Subtype.ext <| h₁.1.symm.trans h₂.1
    · intro w
      exact
        (generatedFiltrationSpace_le_ambient Xq hqreal.measurable_process n) _
          (avoidDiagonalUntilWithEndpoint_measurableSet (X := Xq) n (w : E × E))
  -- Proof comment: sum the endpoint identity over all off-diagonal endpoints to pass from point
  -- masses to the full bounded diagonal-avoidance event.
  calc
    ((κAbs ^ n) a) offDiag =
        ∑' w : {u : E × E // u ∈ offDiag},
          ((κAbs ^ n) a) ({(w : E × E)} : Set (E × E)) := hMass
    _ =
        ∑' w : {u : E × E // u ∈ offDiag},
          μ (avoidDiagonalUntilWithEndpoint Xq n w) := by
            refine tsum_congr fun w ↦ ?_
            symm
            simpa [μ, offDiag] using
              freeAvoidDiagonalEndpointProb_eq_absorbedDiagonalEndpointMass
                (Pq := Pq) (Xq := Xq) (p := p) hp n a (w := (w : E × E)) w.2
    _ = μ {ω | ∀ m ≤ n, (Xq m ω).1 ≠ (Xq m ω).2} := hAvoid.symm

/-- In a realization of the independent product chain, every start hits a diagonal
state charged by the invariant product law almost surely at positive time, provided the
base kernel is irreducible with respect to counting measure and aperiodic. -/
private lemma freePairChosenDiagonalHitsAlmostSurely
    (hp : IsStochasticMatrix p)
    [Kernel.IsIrreducible (Measure.count : Measure E) (discreteMatrixKernel p)]
    (haper : IsAperiodic (discreteMatrixKernel p))
    {π : ProbabilityMeasure E}
    (hπ : Kernel.Invariant (discreteMatrixKernel p) (π : Measure E))
    {x₀ : E}
    (hx₀ :
      0 < (((π : Measure E).prod π) ({(x₀, x₀)} : Set (E × E)))) :
    ∀ a : E × E, everHitsProbability Pq Xq a (x₀, x₀) = 1 := by
  have hMarkov := discreteMatrixKernel_isMarkovKernel p hp
  have hparallel := discreteMatrixKernel_independentProductPairMatrix_eq_parallel
    (p := p) (hMarkov := hMarkov)
  let d : E × E := (x₀, x₀)
  let πq : ProbabilityMeasure (E × E) := π.prod π
  have hπq :
      Kernel.Invariant (discreteMatrixKernel (independentProductPairMatrix p))
        (πq : Measure (E × E)) := by
    simpa [πq, hparallel] using
      Kernel.Invariant.parallelComp (hκ := hMarkov) (hη := hMarkov) hπ hπ
  have hKernelIrr :
      Kernel.IsIrreducible
        (Measure.count : Measure (E × E))
        (discreteMatrixKernel (independentProductPairMatrix p)) := by
    rw [hparallel]
    exact Kernel.IsIrreducible.parallelComp_of_aperiodic
      (hκ := hMarkov) (hη := hMarkov) haper haper
  have hirr : IsIrreducibleMarkovChain Pq Xq :=
    IsMarkovProcessRealization.isIrreducibleMarkovChain
      (κ := discreteMatrixKernel (independentProductPairMatrix p)) hKernelIrr
  have hdPosRec : IsPositiveRecurrentState Pq Xq d :=
    posRecurrent_of_invariantMass_pos
      (κ := fun n ↦ discreteMatrixKernel (independentProductPairMatrix p) ^ n)
      (P := Pq) (X := Xq) (π := πq) (by simpa only [pow_one] using hπq)
      (by simpa [πq, d] using hx₀)
  have hdRec : IsRecurrentState Pq Xq d :=
    positiveRecurrentState_isRecurrentState
      (κ := fun n : ℕ ↦ discreteMatrixKernel (independentProductPairMatrix p) ^ n)
      (P := Pq) (X := Xq) d hdPosRec
  intro a
  have hcomm : 0 < everHitsProbability Pq Xq d a := hirr d a
  -- Proof comment: recurrence of the chosen diagonal state plus positive communication to every
  -- target state forces every start state to hit that diagonal state almost surely.
  simpa [d] using
    (_root_.ProbabilityTheory.IsRecurrentState.reverse_hit_prob_eq_one
      (P := Pq) (X := Xq)
      (κ := fun n : ℕ ↦ discreteMatrixKernel (independentProductPairMatrix p) ^ n)
      (x := d) (y := a) hdRec hcomm)

/-- If one diagonal state is hit almost surely from every start, then
infinite diagonal avoidance has probability `0`. -/
private lemma freePairInfiniteDiagonalAvoidance_measure_zero
    {p : E → E → ℝ≥0∞}
    {x₀ : E}
    [IsMarkovProcessRealization
      (fun n : ℕ ↦ discreteMatrixKernel (independentProductPairMatrix p) ^ n) Pq Xq]
    (hhit : ∀ a : E × E, everHitsProbability Pq Xq a (x₀, x₀) = 1) :
    ∀ a : E × E,
      (Pq a : Measure Ωq) {ω | ∀ n : ℕ, (Xq n ω).1 ≠ (Xq n ω).2} = 0 := by
  intro a
  let μ : Measure Ωq := (Pq a : Measure Ωq)
  let noDiag : Set Ωq := {ω | ∀ n : ℕ, (Xq n ω).1 ≠ (Xq n ω).2}
  let noPositiveHit : Set Ωq := {ω | ∀ m : ℕ, 0 < m → Xq m ω ≠ (x₀, x₀)}
  let hitDiagonalState : Set Ωq := {ω | ∃ m : ℕ, 0 < m ∧ Xq m ω = (x₀, x₀)}
  let hqreal :
      IsMarkovProcessRealization
        (fun n : ℕ ↦ discreteMatrixKernel (independentProductPairMatrix p) ^ n) Pq Xq :=
    inferInstance
  have hNoPositiveHit_meas : MeasurableSet noPositiveHit := by
    have hrepr :
        noPositiveHit =
          ⋂ m : ℕ, if 0 < m then {ω | Xq m ω ≠ (x₀, x₀)} else Set.univ := by
      ext ω
      simp [noPositiveHit]
    rw [hrepr]
    refine MeasurableSet.iInter fun m ↦ ?_
    by_cases hm : 0 < m
    · have hEq :
          MeasurableSet ({ω : Ωq | Xq m ω = (x₀, x₀)} : Set Ωq) := by
        rw [show ({ω : Ωq | Xq m ω = (x₀, x₀)} : Set Ωq) =
            Xq m ⁻¹' ({(x₀, x₀)} : Set (E × E)) by
          ext ω
          simp]
        exact (hqreal.measurable_process m) (measurableSet_singleton (x₀, x₀))
      have hNe :
          MeasurableSet ({ω : Ωq | Xq m ω ≠ (x₀, x₀)} : Set Ωq) := by
        rw [show ({ω : Ωq | Xq m ω ≠ (x₀, x₀)} : Set Ωq) =
            ({ω : Ωq | Xq m ω = (x₀, x₀)} : Set Ωq)ᶜ by
          ext ω
          simp]
        exact hEq.compl
      simpa [hm] using hNe
    · simp [hm]
  have hHit_compl : hitDiagonalState = noPositiveHitᶜ := by
    ext ω
    simp [hitDiagonalState, noPositiveHit]
  have hNoDiag_subset : noDiag ⊆ noPositiveHit := by
    intro ω hω m hm hHitm
    have hOff : (Xq m ω).1 ≠ (Xq m ω).2 := hω m
    simp [hHitm] at hOff
  have hHit_real : μ.real hitDiagonalState = 1 := by
    simpa [μ, hitDiagonalState, everHitsProbability_def] using hhit a
  have hNoPositiveHit_real : μ.real noPositiveHit = 0 := by
    have hsum :
        μ.real noPositiveHit + μ.real hitDiagonalState = μ.real Set.univ := by
      rw [hHit_compl]
      simpa using measureReal_add_measureReal_compl (μ := μ) hNoPositiveHit_meas
    have huniv : μ.real Set.univ = 1 := by
      simp [μ]
    linarith
  have hNoPositiveHit_zero : μ noPositiveHit = 0 := by
    exact (measureReal_eq_zero_iff (μ := μ) (s := noPositiveHit)).1 hNoPositiveHit_real
  -- Proof comment: infinite diagonal avoidance is contained in the event of never hitting the
  -- chosen diagonal state at positive times, and the latter event has zero measure.
  exact le_antisymm
    (le_trans (measure_mono hNoDiag_subset) hNoPositiveHit_zero.le)
    bot_le

/-- For a realization of the free product chain of an irreducible aperiodic stochastic
matrix admitting an invariant probability, the probability of avoiding the diagonal
at every time through `n` tends to zero from each starting pair. -/
private theorem freePairAvoidsDiagonalProb_tendsto_zero
    (hp : IsStochasticMatrix p)
    [Kernel.IsIrreducible (Measure.count : Measure E) (discreteMatrixKernel p)]
    (hinv : ∃ π : ProbabilityMeasure E, Kernel.Invariant (discreteMatrixKernel p) (π : Measure E))
    (haper : IsAperiodic (discreteMatrixKernel p)) :
    ∀ a : E × E,
      Tendsto
        (fun n ↦ (Pq a : Measure Ωq) {ω | ∀ m ≤ n, (Xq m ω).1 ≠ (Xq m ω).2})
        atTop (nhds 0) := by
  -- The product invariant law charges a diagonal state. Almost-sure hitting of that state
  -- and continuity from above give the limit for the bounded avoidance events.
  obtain ⟨π, hπ⟩ := hinv
  obtain ⟨x₀, hx₀⟩ := exists_pos_diagonalSingletonMass_prod π
  have hhit :
      ∀ a : E × E, everHitsProbability Pq Xq a (x₀, x₀) = 1 :=
    freePairChosenDiagonalHitsAlmostSurely
      (p := p) (Pq := Pq) (Xq := Xq) hp haper hπ hx₀
  intro a
  let μ : Measure Ωq := (Pq a : Measure Ωq)
  let offDiag : Set (E × E) := {s : E × E | s.1 ≠ s.2}
  let avoidUpTo : ℕ → Set Ωq := fun n ↦ {ω | ∀ m ≤ n, (Xq m ω).1 ≠ (Xq m ω).2}
  let noDiag : Set Ωq := {ω | ∀ n : ℕ, (Xq n ω).1 ≠ (Xq n ω).2}
  let hqreal :
      IsMarkovProcessRealization
        (fun n : ℕ ↦ discreteMatrixKernel (independentProductPairMatrix p) ^ n) Pq Xq :=
    inferInstance
  have hoffDiag_meas : MeasurableSet offDiag := by
    exact MeasurableSet.of_discrete
  have hAvoid_meas : ∀ n : ℕ, MeasurableSet (avoidUpTo n) := by
    intro n
    have hrepr :
        avoidUpTo n = ⋂ m : ℕ, if m ≤ n then Xq m ⁻¹' offDiag else Set.univ := by
      ext ω
      simp [avoidUpTo, offDiag]
    rw [hrepr]
    refine MeasurableSet.iInter fun m ↦ ?_
    by_cases hm : m ≤ n
    · simpa [hm] using (hqreal.measurable_process m) hoffDiag_meas
    · simp [hm]
  have hAntitone : Antitone avoidUpTo := by
    intro n m hnm ω hω k hk
    exact hω k (le_trans hk hnm)
  have hInter : (⋂ n : ℕ, avoidUpTo n) = noDiag := by
    ext ω
    constructor
    · intro hω m
      exact (Set.mem_iInter.1 hω) m m le_rfl
    · intro hω
      refine Set.mem_iInter.2 ?_
      intro n
      exact fun m _ ↦ hω m
  have hAvoid_tendsto :
      Tendsto (fun n ↦ μ (avoidUpTo n)) atTop (nhds (μ (⋂ n : ℕ, avoidUpTo n))) := by
    exact
      tendsto_measure_iInter_atTop
        (μ := μ)
        (s := avoidUpTo)
        (fun n ↦ (hAvoid_meas n).nullMeasurableSet)
        hAntitone
        ⟨0, measure_ne_top _ _⟩
  have hNoDiag_zero : μ noDiag = 0 := by
    simpa [μ, noDiag] using
      freePairInfiniteDiagonalAvoidance_measure_zero
        (p := p) (Pq := Pq) (Xq := Xq) (x₀ := x₀) hhit a
  -- Proof comment: continuity from above reduces the bounded avoidance probabilities to the
  -- infinite diagonal-avoidance event, which is null by the almost-sure hitting helper.
  simpa [μ, hInter, hNoDiag_zero] using hAvoid_tendsto

end IndependentProductPairAvoidance

/-- Every off-diagonal endpoint mass of the coalescent equals the
corresponding endpoint mass of the diagonal-absorbed free product-pair chain. -/
private theorem coalescentOffDiagonalEndpointMass_eq_absorbedProductPairEndpointMass
    {p : E → E → ℝ≥0∞} (_hp : IsStochasticMatrix p) :
    ∀ n : ℕ, ∀ a : E × E, ∀ {w : E × E}, w.1 ≠ w.2 →
      ((discreteMatrixKernel (independentCoalescentMatrix p) ^ n) a) ({w} : Set (E × E)) =
        ((discreteMatrixKernel (independentProductPairAbsorbDiagonalMatrix p) ^ n) a)
          ({w} : Set (E × E)) := by
  let κc : Kernel (E × E) (E × E) := discreteMatrixKernel (independentCoalescentMatrix p)
  let κAbs : Kernel (E × E) (E × E) :=
    discreteMatrixKernel (independentProductPairAbsorbDiagonalMatrix p)
  intro n
  induction n with
  | zero =>
      intro a w hw
      simp
  | succ n ih =>
      intro a w hw
      rw [Kernel.pow_succ_apply_eq_lintegral κc n a (measurableSet_singleton w),
        Kernel.pow_succ_apply_eq_lintegral κAbs n a (measurableSet_singleton w)]
      rw [MeasureTheory.lintegral_countable', MeasureTheory.lintegral_countable']
      refine tsum_congr fun c ↦ ?_
      rcases c with ⟨u, v⟩
      by_cases hc : u ≠ v
      · rw [discreteMatrixKernel_apply_singleton, discreteMatrixKernel_apply_singleton]
        rw [independentCoalescentMatrix_apply_of_ne (p := p) hc]
        have hmass := ih a (w := (u, v)) hc
        simpa [κAbs, independentProductPairAbsorbDiagonalMatrix, independentProductPairMatrix, hc,
          mul_assoc, mul_left_comm, mul_comm] using
          congrArg (fun t ↦ p u w.1 * p v w.2 * t) hmass
      · have hdiag : u = v := by
          simpa using hc
        have hcoalescent_zero : κc (u, v) ({w} : Set (E × E)) = 0 := by
          subst hdiag
          rw [discreteMatrixKernel_apply_singleton]
          exact independentCoalescentMatrix_apply_diag_of_ne (p := p) (x := u) (h := hw)
        have habs_zero : κAbs (u, v) ({w} : Set (E × E)) = 0 := by
          have hws : w ≠ (v, v) := by
            intro hEq
            have hwdiag : w.1 = w.2 := by
              simp [hEq]
            exact hw hwdiag
          rw [discreteMatrixKernel_apply_singleton]
          simp [independentProductPairAbsorbDiagonalMatrix, hdiag, hws]
        rw [hcoalescent_zero, habs_zero]
        simp

/-- Summing the endpoint transport over all off-diagonal targets gives
equality of the full off-diagonal masses. -/
private theorem coalescentOffDiagonalMass_eq_absorbedProductPairOffDiagonalMass
    {p : E → E → ℝ≥0∞} (hp : IsStochasticMatrix p) (a : E × E) (n : ℕ) :
    ((discreteMatrixKernel (independentCoalescentMatrix p) ^ n) a)
      {s : E × E | s.1 ≠ s.2} =
      ((discreteMatrixKernel (independentProductPairAbsorbDiagonalMatrix p) ^ n) a)
        {s : E × E | s.1 ≠ s.2} := by
  let κc : Kernel (E × E) (E × E) := discreteMatrixKernel (independentCoalescentMatrix p)
  let κAbs : Kernel (E × E) (E × E) :=
    discreteMatrixKernel (independentProductPairAbsorbDiagonalMatrix p)
  let offDiag : Set (E × E) := {s : E × E | s.1 ≠ s.2}
  have hMassC :
      ((κc ^ n) a) offDiag =
        ∑' w : {u : E × E // u ∈ offDiag},
          ((κc ^ n) a) ({(w : E × E)} : Set (E × E)) := by
    calc
      ((κc ^ n) a) offDiag =
          ∑' w : E × E,
            offDiag.indicator (fun w ↦ ((κc ^ n) a) ({w} : Set (E × E))) w := by
                simpa using
                  (Measure.tsum_indicator_apply_singleton ((κc ^ n) a) offDiag
                    (show MeasurableSet offDiag from MeasurableSet.of_discrete)).symm
      _ =
          ∑' w : {u : E × E // u ∈ offDiag},
            ((κc ^ n) a) ({(w : E × E)} : Set (E × E)) := by
              rw [← tsum_subtype offDiag
                (fun w : E × E ↦ ((κc ^ n) a) ({w} : Set (E × E)))]
  have hMassAbs :
      ((κAbs ^ n) a) offDiag =
        ∑' w : {u : E × E // u ∈ offDiag},
          ((κAbs ^ n) a) ({(w : E × E)} : Set (E × E)) := by
    calc
      ((κAbs ^ n) a) offDiag =
          ∑' w : E × E,
            offDiag.indicator (fun w ↦ ((κAbs ^ n) a) ({w} : Set (E × E))) w := by
                simpa using
                  (Measure.tsum_indicator_apply_singleton ((κAbs ^ n) a) offDiag
                    (show MeasurableSet offDiag from MeasurableSet.of_discrete)).symm
      _ =
          ∑' w : {u : E × E // u ∈ offDiag},
            ((κAbs ^ n) a) ({(w : E × E)} : Set (E × E)) := by
              rw [← tsum_subtype offDiag
                (fun w : E × E ↦ ((κAbs ^ n) a) ({w} : Set (E × E)))]
  -- Proof comment: after expanding both off-diagonal masses into singleton sums, the endpoint
  -- transport applies term-by-term.
  rw [hMassC, hMassAbs]
  refine tsum_congr fun w ↦ ?_
  exact
    coalescentOffDiagonalEndpointMass_eq_absorbedProductPairEndpointMass
      (p := p) hp n a (w := (w : E × E)) w.2

/-- The absorbed free product-pair chain should lose all off-diagonal
mass because the free pair chain hits the diagonal almost surely. -/
private theorem absorbedProductPair_offDiagonalMass_tendsto_zero
    {p : E → E → ℝ≥0∞} (hp : IsStochasticMatrix p)
    [Kernel.IsIrreducible (Measure.count : Measure E) (discreteMatrixKernel p)]
    (hinv : ∃ π : ProbabilityMeasure E, Kernel.Invariant (discreteMatrixKernel p) (π : Measure E))
    (haper : IsAperiodic (discreteMatrixKernel p)) :
    ∀ a : E × E,
      Tendsto
        (fun n ↦
          ((discreteMatrixKernel (independentProductPairAbsorbDiagonalMatrix p) ^ n) a)
            {s : E × E | s.1 ≠ s.2})
        atTop (nhds 0) := by
  let κq := discreteMatrixKernel (independentProductPairMatrix p)
  have hMarkov : IsMarkovKernel κq :=
    discreteMatrixKernel_isMarkovKernel _ (independentProductPairMatrix_isStochastic hp)
  let Pq := @Kernel.pathLaw _ _ κq hMarkov
  have hqReal : IsMarkovProcessRealization (fun n : ℕ ↦ κq ^ n) Pq Function.eval :=
    @Kernel.instPathLawRealization _ _ inferInstance κq hMarkov
  intro a
  have havoid :
      Tendsto
        (fun n ↦ (Pq a : Measure (ℕ → E × E)) {ω | ∀ m ≤ n, (Function.eval m ω).1 ≠
          (Function.eval m ω).2})
        atTop (nhds 0) :=
    freePairAvoidsDiagonalProb_tendsto_zero
      (p := p) (Pq := Pq) (Xq := Function.eval) (hqReal := hqReal) hp hinv haper a
  have hrewrite :
      (fun n ↦
        ((discreteMatrixKernel (independentProductPairAbsorbDiagonalMatrix p) ^ n) a)
          {s : E × E | s.1 ≠ s.2}) =
        (fun n ↦
          (Pq a : Measure (ℕ → E × E)) {ω | ∀ m ≤ n, (Function.eval m ω).1 ≠
            (Function.eval m ω).2}) := by
          funext n
          exact
            absorbedPair_offDiagonalMass_eq_avoidanceProb
              (p := p) (Pq := Pq) (Xq := Function.eval) (hqReal := hqReal) hp a n
  -- Proof comment: rewrite absorbed off-diagonal mass as bounded diagonal-avoidance probability
  -- for the realized free pair chain, and then apply the almost-sure hitting limit.
  simpa [hrewrite] using havoid

/-- The current disagreement probability of the coalescent equals the
off-diagonal mass of the diagonal-absorbed free product-pair chain. -/
private theorem coalescentCurrentDisagreement_eq_absorbedProductPairOffDiagonalMass
    {p : E → E → ℝ≥0∞}
    {P : E × E → ProbabilityMeasure Ω} {Z : ℕ → Ω → E × E}
    (hrealization :
      IsMarkovProcessRealization
        (fun n : ℕ ↦ discreteMatrixKernel (independentCoalescentMatrix p) ^ n) P Z)
    (hp : IsStochasticMatrix p) (a : E × E) (n : ℕ) :
    (P a : Measure Ω) {ω | (Z n ω).1 ≠ (Z n ω).2} =
      ((discreteMatrixKernel (independentProductPairAbsorbDiagonalMatrix p) ^ n) a)
        {s : E × E | s.1 ≠ s.2} := by
  let offDiag : Set (E × E) := {s : E × E | s.1 ≠ s.2}
  have hoffDiag_meas : MeasurableSet offDiag := by
    exact MeasurableSet.of_discrete
  have hpreimage :
      {ω | (Z n ω).1 ≠ (Z n ω).2} = Z n ⁻¹' offDiag := by
    ext ω
    simp [offDiag]
  -- Proof comment: rewrite the current disagreement event through the realized coalescent law,
  -- then invoke the off-diagonal mass transport to the absorbed free pair chain.
  calc
    (P a : Measure Ω) {ω | (Z n ω).1 ≠ (Z n ω).2}
        = ((discreteMatrixKernel (independentCoalescentMatrix p) ^ n) a) offDiag := by
            rw [hpreimage,
              ← Measure.map_apply (hrealization.measurable_process n) hoffDiag_meas,
              hrealization.transition_eq a n]
    _ =
        ((discreteMatrixKernel (independentProductPairAbsorbDiagonalMatrix p) ^ n) a) offDiag := by
          exact coalescentOffDiagonalMass_eq_absorbedProductPairOffDiagonalMass
            (p := p) hp a n

/-- For a countable discrete state space, every realization of the independent coalescent
semigroup is a successful Markov coupling if the base matrix kernel is irreducible with respect
to counting measure, aperiodic, and admits an invariant probability measure. For each starting
pair, the probability of any disagreement at or after time `n` tends to zero. -/
public theorem isSuccessfulMarkovCoupling
    {p : E → E → ℝ≥0∞}
    {P : E × E → ProbabilityMeasure Ω} {Z : ℕ → Ω → E × E}
    [Kernel.IsIrreducible (Measure.count : Measure E) (discreteMatrixKernel p)]
    (hinv : ∃ π : ProbabilityMeasure E, Kernel.Invariant (discreteMatrixKernel p) (π : Measure E))
    (haper : IsAperiodic (discreteMatrixKernel p))
    (hrealization :
      IsMarkovProcessRealization
        (fun n : ℕ ↦ discreteMatrixKernel (independentCoalescentMatrix p) ^ n) P Z) :
    IsSuccessfulMarkovCoupling p P Z := by
  have hp : IsStochasticMatrix p :=
    @isStochasticMatrix_of_realization _ _ _ _ _ _ P Z hrealization
  refine
    { toIsMarkovCoupling :=
        @isMarkovCoupling _ _ _ _ _ _ p P Z hrealization
      tail_disagreement_tendsto_zero := ?_ }
  intro x y
  have hcurrent :
      Tendsto
        (fun n ↦ (P (x, y) : Measure Ω) {ω | (Z n ω).1 ≠ (Z n ω).2})
        atTop (nhds 0) := by
          have habsorbed :=
            absorbedProductPair_offDiagonalMass_tendsto_zero
              (p := p) hp hinv haper (x, y)
          have hrewrite :
              (fun n ↦ (P (x, y) : Measure Ω) {ω | (Z n ω).1 ≠ (Z n ω).2}) =
                (fun n ↦
                  ((discreteMatrixKernel (independentProductPairAbsorbDiagonalMatrix p) ^ n) (x, y))
                    {s : E × E | s.1 ≠ s.2}) := by
                      funext n
                      exact
                        coalescentCurrentDisagreement_eq_absorbedProductPairOffDiagonalMass
                          (p := p) (P := P) (Z := Z) hrealization hp (x, y) n
          simpa [hrewrite] using habsorbed
  -- Proof comment: squeeze the tail disagreement between `0` and the current disagreement
  -- probability, using that once the coalescent meets it can never separate again.
  exact
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hcurrent (fun _ ↦ zero_le)
      (@tailDisagreement_le_currentDisagreement _ _ _ _ _ P Z p _ hrealization _ hp x y)

end ProbabilityTheory.Coalescent

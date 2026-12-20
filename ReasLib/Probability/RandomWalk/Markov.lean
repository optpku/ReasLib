/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.RandomWalk.PartialSum
public import ReasLib.Probability.Process.RandomMapping
public import ReasLib.Probability.Process.Markov.Matrix
public import ReasLib.Probability.Process.FiniteHistory
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.HasLaw
import ReasLib.Probability.Process.Markov.OneStep
import ReasLib.Probability.Independence.FiniteHistory
import ReasLib.Probability.Kernel.MapWithInput
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Translation-invariant Markov chains as integer walks

A translation-invariant transition matrix on the integers is determined by
its row at zero. Adding independent increments with this law gives a process
whose conditional next-step law is the origin row translated by the current
position.

The module constructs a walk with the initial state carried as a separate
coordinate and compares its finite histories with direct partial sums and
random-mapping trajectories. These constructions recover the finite-dimensional
laws of a chain with the given transition matrix.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory

noncomputable section

namespace ProbabilityTheory

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]

-- Proof sketch: unfold the recursive definition of `stochasticMatrixTrajectory`; at each step the
-- random map adds the current increment `Z n`, so induction on `n` identifies the trajectory with
-- the initial state plus the partial-sum process `randomWalkProcess Z`.
/-- The random mapping trajectory driven by `R_n(y) = y + Z_n` is the initial state plus the
partial sums of the increment sequence. -/
theorem stochasticMatrixTrajectory_add_eq_randomWalkProcess
    {Ω' : Type v} (Z : ℕ → Ω' → ℤ) (x : ℤ) :
    ∀ n : ℕ,
      stochasticMatrixTrajectory (fun k ω y ↦ y + Z k ω) x n =
        fun ω ↦ x + randomWalkProcess Z n ω := by
  intro n
  induction n with
  | zero =>
      -- At time `0`, both constructions are the constant path at the start state `x`.
      funext ω
      simp [stochasticMatrixTrajectory_zero, randomWalkProcess_apply]
  | succ n ih =>
      -- The recursive step adds the fresh increment `Z n` to the previous partial sum.
      funext ω
      rw [stochasticMatrixTrajectory_succ, ih]
      simp [randomWalkProcess_apply, Finset.sum_range_succ, add_left_comm, add_comm]

/-- The partial-sum tuple and the stochastic-matrix trajectory tuple have the same law. -/
private lemma directRandomWalkTuple_map_eq_stochasticMatrixTrajectory
    {Ω' : Type v} [MeasurableSpace Ω'] (Q : ProbabilityMeasure Ω') (Z : ℕ → Ω' → ℤ) (x : ℤ)
    {n : ℕ} (times : Fin (n + 1) → ℕ) :
    (Q : Measure Ω').map (fun ω i ↦ x + randomWalkProcess Z (times i) ω) =
      (Q : Measure Ω').map
        (fun ω i ↦ stochasticMatrixTrajectory (fun k ω' y ↦ y + Z k ω') x (times i) ω) := by
  -- Proof comment: rewrite each coordinate of the tuple with the trajectory/partial-sum identity
  -- and then transport the measure by pointwise equality of the tuple maps.
  refine Measure.map_congr <| Filter.Eventually.of_forall fun ω ↦ ?_
  funext i
  simpa using (congrFun (stochasticMatrixTrajectory_add_eq_randomWalkProcess Z x (times i)) ω).symm

/-- The auxiliary walk keeps the start state in the first coordinate
and adds the partial sums of the increment sequence from the second coordinate. -/
@[expose] def productStartRandomWalk {Ω' : Type v} [MeasurableSpace Ω'] (Z : ℕ → Ω' → ℤ) :
    ℕ → (ℤ × Ω') → ℤ :=
  fun n s ↦ s.1 + randomWalkProcess (fun k t ↦ Z k t.2) n s

/-- The auxiliary law starts deterministically from `x` and carries the
increment space in the second coordinate. -/
@[expose] def productStartRandomWalkMeasure {Ω' : Type v} [MeasurableSpace Ω'] (Q : ProbabilityMeasure Ω')
    (x : ℤ) : ProbabilityMeasure (ℤ × Ω') :=
  ⟨(Measure.dirac x).prod (Q : Measure Ω'), inferInstance⟩

/-- Translating the origin row of a translation-invariant step matrix
gives the row at `y`. -/
lemma translatedStep_hasLaw_of_translationInvariantStepMatrix
    (p : ℤ → ℤ → ℝ≥0∞) (hp : IsTranslationInvariantStepMatrix p)
    {Ω' : Type v} [MeasurableSpace Ω'] {μ : Measure Ω'} {W : Ω' → ℤ}
    (hW : HasLaw W (discreteMatrixKernel p 0) μ) (y : ℤ) :
    HasLaw (fun ω ↦ y + W ω) (discreteMatrixKernel p y) μ := by
  have htranslate :
      HasLaw (fun z : ℤ ↦ y + z) (discreteMatrixKernel p y) (discreteMatrixKernel p 0) := by
    refine ⟨by fun_prop, ?_⟩
    refine Measure.ext_of_singleton fun z ↦ ?_
    -- Proof comment: compare the translated origin row and the `y`-row on singleton atoms.
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton z)]
    have hpreimage : (fun w : ℤ ↦ y + w) ⁻¹' ({z} : Set ℤ) = {z - y} := by
      ext w
      constructor <;> intro hw <;> simp at hw ⊢ <;> omega
    rw [hpreimage]
    rw [discreteMatrixKernel_singleton, discreteMatrixKernel_singleton]
    exact (hp y z).symm
  -- Proof comment: push the translated row law through the law of `W`.
  exact htranslate.fun_comp hW

/-- The finite history tuple of the auxiliary walk up to time `s`. -/
private def productStartRandomWalkHistoryTuple {Ω' : Type v} [MeasurableSpace Ω'] (Z : ℕ → Ω' → ℤ)
    (s : ℕ) : (ℤ × Ω') → Fin (s + 1) → ℤ :=
  fun ω i ↦ productStartRandomWalk Z i ω

/-- The finite history tuple of the random walk started from `x` and
driven directly on the increment space `Ω'`. -/
private def startRandomWalkHistoryTuple {Ω' : Type v} [MeasurableSpace Ω'] (Z : ℕ → Ω' → ℤ) (x : ℤ)
    (s : ℕ) : Ω' → Fin (s + 1) → ℤ :=
  fun ω i ↦ x + randomWalkProcess Z i ω

/-- Fixing the deterministic start `x` identifies the auxiliary-history
tuple on `ℤ × Ω'` with the direct random-walk history tuple on `Ω'`. -/
private lemma productStartRandomWalkHistoryTuple_comp_prodMk
    {Ω' : Type v} [MeasurableSpace Ω'] (Z : ℕ → Ω' → ℤ) (x : ℤ) (s : ℕ) :
    productStartRandomWalkHistoryTuple Z s ∘ (fun ω ↦ (x, ω)) =
      startRandomWalkHistoryTuple Z x s := by
  -- Proof comment: evaluating the auxiliary walk at `(x, ω)` removes the first coordinate and
  -- leaves the direct random-walk partial sums.
  funext ω
  funext i
  simp [productStartRandomWalkHistoryTuple, startRandomWalkHistoryTuple, productStartRandomWalk,
    randomWalkProcess_apply]

/-- Fixing the deterministic start `x` identifies the auxiliary walk at
time `n` with the direct random walk on the increment space. -/
lemma productStartRandomWalk_comp_prodMk
    {Ω' : Type v} [MeasurableSpace Ω'] (Z : ℕ → Ω' → ℤ) (x : ℤ) (n : ℕ) :
    productStartRandomWalk Z n ∘ (fun ω ↦ (x, ω)) =
      fun ω ↦ x + randomWalkProcess Z n ω := by
  -- Proof comment: evaluating the auxiliary state at `(x, ω)` removes the deterministic first
  -- coordinate.
  funext ω
  simp [productStartRandomWalk, randomWalkProcess_apply]

/-- At time `0` the auxiliary walk is just the first projection. -/
theorem productStartRandomWalk_zero
    {Ω' : Type v} [MeasurableSpace Ω'] (Z : ℕ → Ω' → ℤ) :
    productStartRandomWalk Z 0 = fun s ↦ s.1 := by
  -- Proof comment: the direct walk starts from the deterministic first coordinate before any
  -- increment is added.
  funext s
  simp [productStartRandomWalk, randomWalkProcess_apply]

/-- One auxiliary step adds the fresh increment `Z n` to the current
auxiliary state. -/
lemma productStartRandomWalk_succ
    {Ω' : Type v} [MeasurableSpace Ω'] (Z : ℕ → Ω' → ℤ) (n : ℕ) :
    productStartRandomWalk Z (n + 1) =
      fun s ↦ productStartRandomWalk Z n s + Z n s.2 := by
  -- Proof comment: split the next partial sum into the previous sum and the new last increment.
  funext s
  simp [productStartRandomWalk, randomWalkProcess_apply, Finset.sum_range_succ, add_left_comm,
    add_comm]

/-- Measurable increments give measurable auxiliary coordinates. -/
lemma measurable_productStartRandomWalk
    {Ω' : Type v} [MeasurableSpace Ω'] (Z : ℕ → Ω' → ℤ)
    (hZ_meas : ∀ n : ℕ, Measurable (Z n)) :
    ∀ n : ℕ, Measurable (productStartRandomWalk Z n) := by
  intro n
  induction n with
  | zero =>
      -- Proof comment: the time-zero auxiliary state is the measurable first projection.
      simpa [productStartRandomWalk_zero] using measurable_fst
  | succ n ih =>
      -- Proof comment: the recursive step is the sum of the previous state and the new
      -- increment pulled back along `Prod.snd`.
      rw [productStartRandomWalk_succ]
      exact ih.add ((hZ_meas n).comp measurable_snd)

/-- The finite history tuple generates exactly the time-`s`
σ-algebra of the auxiliary walk. -/
private lemma generatedFiltrationSpace_productStartRandomWalk_eq_historyTupleComap
    {Ω' : Type v} [MeasurableSpace Ω'] (Z : ℕ → Ω' → ℤ) (s : ℕ) :
    generatedFiltrationSpace (productStartRandomWalk Z) s =
      MeasurableSpace.comap (productStartRandomWalkHistoryTuple Z s) inferInstance := by
  let times : Fin (s + 1) → ℕ := fun i ↦ i
  have htimes : StrictMono times := fun i j hij ↦ hij
  have hleft :
      MeasurableSpace.comap (productStartRandomWalkHistoryTuple Z s) inferInstance ≤
        generatedFiltrationSpace (productStartRandomWalk Z) s := by
    -- Proof comment: the history tuple is measurable with respect to the generated filtration
    -- because each sampled time is at most `s`.
    simpa [productStartRandomWalkHistoryTuple, times] using!
      (historyTuple_comap_le_generatedFiltrationSpace (productStartRandomWalk Z) times htimes)
  have hright :
      generatedFiltrationSpace (productStartRandomWalk Z) s ≤
        MeasurableSpace.comap (productStartRandomWalkHistoryTuple Z s) inferInstance := by
    -- Proof comment: every generator `X t` with `t ≤ s` is recovered by evaluating the history
    -- tuple at the coordinate `⟨t, t < s + 1⟩`.
    rw [generatedFiltrationSpace]
    refine iSup₂_le fun t ht ↦ ?_
    let i : Fin (s + 1) := ⟨t, Nat.lt_succ_of_le ht⟩
    have hCoord :
        Measurable[MeasurableSpace.comap (productStartRandomWalkHistoryTuple Z s) inferInstance]
          (fun ω ↦ productStartRandomWalkHistoryTuple Z s ω i) := by
      exact (measurable_pi_apply i).comp
        (comap_measurable (productStartRandomWalkHistoryTuple Z s))
    simpa [productStartRandomWalkHistoryTuple, i] using hCoord.comap_le
  exact le_antisymm hright hleft

/-- Reconstruct the direct random-walk history from the prefix
increment tuple. -/
private def prefixIncrementHistoryMap (x : ℤ) (s : ℕ) : (Fin s → ℤ) → Fin (s + 1) → ℤ :=
  fun u i ↦ x + ∑ j : Fin i, u ⟨(j : ℕ), lt_of_lt_of_le j.2 (Nat.le_of_lt_succ i.2)⟩

/-- The history reconstruction map is measurable. -/
private lemma measurable_prefixIncrementHistoryMap (x : ℤ) (s : ℕ) :
    Measurable (prefixIncrementHistoryMap x s) := by
  -- Proof comment: each history coordinate is integer-valued, hence measurable on the discrete
  -- state space.
  refine Measurable.of_eval fun _ ↦ Measurable.of_discrete

/-- The direct random-walk history tuple is reconstructed from the
prefix increment tuple by taking partial sums. -/
private lemma startRandomWalkHistoryTuple_eq_prefixHistory_comp
    {Ω' : Type v} [MeasurableSpace Ω'] (Z : ℕ → Ω' → ℤ) (x : ℤ) (s : ℕ) :
    startRandomWalkHistoryTuple Z x s =
      prefixIncrementHistoryMap x s ∘ (fun ω ↦ fun i : Fin s ↦ Z i ω) := by
  funext ω
  funext i
  -- Proof comment: each history coordinate is the start state plus the sum of the preceding
  -- increments, rewritten from `Finset.range i` to `Fin i`.
  rw [startRandomWalkHistoryTuple, Function.comp_apply, randomWalkProcess_apply,
    ← Fin.sum_univ_eq_sum_range]
  simp [prefixIncrementHistoryMap]

/-- If the increments are measurable, then the direct random-walk
history tuple is measurable. -/
private lemma measurableStartRandomWalkHistoryTuple
    {Ω' : Type v} [MeasurableSpace Ω'] (Z : ℕ → Ω' → ℤ)
    (hZ_meas : ∀ n : ℕ, Measurable (Z n)) (x : ℤ) (s : ℕ) :
    Measurable (startRandomWalkHistoryTuple Z x s) := by
  rw [startRandomWalkHistoryTuple_eq_prefixHistory_comp (Z := Z) (x := x) (s := s)]
  refine (measurable_prefixIncrementHistoryMap x s).comp ?_
  refine Measurable.of_eval fun i ↦ ?_
  exact hZ_meas i

/-- Under the increment law `Q`, the direct random-walk history up to
time `s` depends only on the prefix increments and is independent of the fresh increment `Z s`. -/
private lemma startRandomWalkHistoryTuple_indep_increment
    {Ω' : Type v} [MeasurableSpace Ω'] (Q : ProbabilityMeasure Ω') (Z : ℕ → Ω' → ℤ)
    (hZ_meas : ∀ n : ℕ, Measurable (Z n)) (hZ_indep : iIndepFun Z (Q : Measure Ω'))
    (x : ℤ) (s : ℕ) :
    IndepFun (startRandomWalkHistoryTuple Z x s) (Z s) (Q : Measure Ω') := by
  have hPrefix :
      IndepFun (fun ω ↦ fun i : Fin s ↦ Z i ω) (Z s) (Q : Measure Ω') := by
    have hHistory :
        (fun ω ↦ randomized_block_history (fun k ↦ Z k ω) s) =
          (fun ω (i : Fin s) ↦ Z i ω) := by
      funext ω i
      exact randomized_block_history_apply (fun k ↦ Z k ω) s i
    rw [← hHistory]
    exact randomizedBlockHistoryIndepCurrent s hZ_meas hZ_indep
  -- Route correction: factor the direct walk history through the prefix increment tuple and
  -- compose the block-independence statement once.
  rw [startRandomWalkHistoryTuple_eq_prefixHistory_comp (Z := Z) (x := x) (s := s)]
  simpa [Function.comp] using
    hPrefix.comp (measurable_prefixIncrementHistoryMap x s) measurable_id

/-- The auxiliary walk is the stochastic-matrix trajectory driven by
`R_n(y) = y + Z_n`, started from the first coordinate. -/
private lemma productStartRandomWalk_eq_stochasticMatrixTrajectory
    {Ω' : Type v} [MeasurableSpace Ω'] (Z : ℕ → Ω' → ℤ) (n : ℕ) :
    productStartRandomWalk Z n =
      fun s : ℤ × Ω' ↦
        stochasticMatrixTrajectory (fun k t y ↦ y + Z k t.2) s.1 n s := by
  -- Proof comment: specialize the trajectory/partial-sum identity to the product space
  -- `ℤ × Ω'`.
  funext s
  simpa [productStartRandomWalk] using
    congrFun
      (stochasticMatrixTrajectory_add_eq_randomWalkProcess (fun k (t : ℤ × Ω') ↦ Z k t.2) s.1 n)
      s |>.symm

/-- Under the product start law, the auxiliary walk starts from the
deterministic state `x`. -/
lemma productStartRandomWalk_initial
    {Ω' : Type v} [MeasurableSpace Ω'] (Q : ProbabilityMeasure Ω') (Z : ℕ → Ω' → ℤ) (x : ℤ) :
    (productStartRandomWalkMeasure Q x : Measure (ℤ × Ω')).map (productStartRandomWalk Z 0) =
      Measure.dirac x := by
  -- Proof comment: at time `0` the auxiliary walk is `Prod.fst`, and the first marginal of
  -- `δ_x ⊗ Q` is `δ_x`.
  rw [productStartRandomWalk_zero]
  simp [productStartRandomWalkMeasure]

/-- The auxiliary tuple law agrees with the stochastic-matrix
trajectory tuple under the increment law `Q`. -/
private lemma productStartRandomWalk_map_eq_stochasticMatrixTrajectory
    {Ω' : Type v} [MeasurableSpace Ω'] (Q : ProbabilityMeasure Ω') (Z : ℕ → Ω' → ℤ)
    (hZ_meas : ∀ n : ℕ, Measurable (Z n)) (x : ℤ) {n : ℕ}
    (times : Fin (n + 1) → ℕ) :
    (productStartRandomWalkMeasure Q x : Measure (ℤ × Ω')).map
        (fun s i ↦ productStartRandomWalk Z (times i) s) =
      (Q : Measure Ω').map
        (fun ω i ↦ stochasticMatrixTrajectory (fun k ω' y ↦ y + Z k ω') x (times i) ω) := by
  have hMapMeas : Measurable (fun s i ↦ productStartRandomWalk Z (times i) s) := by
    -- Proof comment: coordinatewise measurability reduces the tuple map to the measurable
    -- auxiliary coordinates.
    refine Measurable.of_eval fun i ↦ ?_
    exact measurable_productStartRandomWalk Z hZ_meas (times i)
  -- Proof comment: `δ_x ⊗ Q` is the pushforward of `Q` by `ω ↦ (x, ω)`, so the comparison is a
  -- pointwise rewrite of the auxiliary walk into the trajectory formula.
  calc
    (productStartRandomWalkMeasure Q x : Measure (ℤ × Ω')).map
        (fun s i ↦ productStartRandomWalk Z (times i) s)
      = (Q : Measure Ω').map (fun ω i ↦ productStartRandomWalk Z (times i) (x, ω)) := by
          change Measure.map (fun s i ↦ productStartRandomWalk Z (times i) s)
            ((Measure.dirac x).prod (Q : Measure Ω')) =
              Measure.map (fun ω i ↦ productStartRandomWalk Z (times i) (x, ω)) (Q : Measure Ω')
          rw [Measure.dirac_prod]
          rw [Measure.map_map hMapMeas measurable_prodMk_left]
          refine Measure.map_congr <| Filter.Eventually.of_forall fun ω ↦ ?_
          rfl
    _ = (Q : Measure Ω').map
          (fun ω i ↦ stochasticMatrixTrajectory (fun k ω' y ↦ y + Z k ω') x (times i) ω) := by
            refine Measure.map_congr <| Filter.Eventually.of_forall fun ω ↦ ?_
            funext i
            calc
              productStartRandomWalk Z (times i) (x, ω) = x + randomWalkProcess Z (times i) ω := by
                simp [productStartRandomWalk, randomWalkProcess_apply]
              _ = stochasticMatrixTrajectory (fun k ω' y ↦ y + Z k ω') x (times i) ω := by
                  simpa using congrFun
                    (stochasticMatrixTrajectory_add_eq_randomWalkProcess Z x (times i)) ω |>.symm

/-- The auxiliary tuple law also agrees directly with the partial-sum
tuple under `Q`. -/
private lemma productStartRandomWalk_map_eq_directRandomWalkTuple
    {Ω' : Type v} [MeasurableSpace Ω'] (Q : ProbabilityMeasure Ω') (Z : ℕ → Ω' → ℤ)
    (hZ_meas : ∀ n : ℕ, Measurable (Z n)) (x : ℤ) {n : ℕ}
    (times : Fin (n + 1) → ℕ) :
    (productStartRandomWalkMeasure Q x : Measure (ℤ × Ω')).map
        (fun s i ↦ productStartRandomWalk Z (times i) s) =
      (Q : Measure Ω').map (fun ω i ↦ x + randomWalkProcess Z (times i) ω) := by
  -- Proof comment: first rewrite the auxiliary tuple to the trajectory tuple, then collapse that
  -- tuple back to the direct partial-sum description.
  calc
    (productStartRandomWalkMeasure Q x : Measure (ℤ × Ω')).map
        (fun s i ↦ productStartRandomWalk Z (times i) s)
      = (Q : Measure Ω').map
          (fun ω i ↦ stochasticMatrixTrajectory (fun k ω' y ↦ y + Z k ω') x (times i) ω) := by
            exact productStartRandomWalk_map_eq_stochasticMatrixTrajectory Q Z hZ_meas x times
    _ = (Q : Measure Ω').map (fun ω i ↦ x + randomWalkProcess Z (times i) ω) := by
          symm
          exact directRandomWalkTuple_map_eq_stochasticMatrixTrajectory Q Z x times

/-- The history-dependent next-step kernel translates the origin row
by the last observed position in the history tuple. -/
private def historyStepKernel (p : ℤ → ℤ → ℝ≥0∞) (s : ℕ) :
    Kernel (Fin (s + 1) → ℤ) ℤ :=
  (Kernel.const (Fin (s + 1) → ℤ) (discreteMatrixKernel p 0)).mapWithInput
    (fun h z ↦ h (Fin.last s) + z)

/-- `historyStepKernel p s` is the pushforward of the origin row by translation with the last
history coordinate. -/
private lemma historyStepKernel_apply
    (p : ℤ → ℤ → ℝ≥0∞) (s : ℕ) (h : Fin (s + 1) → ℤ) :
    historyStepKernel p s h =
      Measure.map (fun z : ℤ ↦ h (Fin.last s) + z) (discreteMatrixKernel p 0) := by
  unfold historyStepKernel
  exact Kernel.mapWithInput_apply _ (by
    change Measurable (fun z : (Fin (s + 1) → ℤ) × ℤ ↦ z.1 (Fin.last s) + z.2)
    fun_prop) h

/-- Translation invariance identifies the history-step kernel with the
transition row at the last observed state. -/
private lemma historyStepKernel_row
    (p : ℤ → ℤ → ℝ≥0∞) (hp : IsTranslationInvariantStepMatrix p)
    (s : ℕ) (h : Fin (s + 1) → ℤ) :
    historyStepKernel p s h = discreteMatrixKernel p (h (Fin.last s)) := by
  have hid :
      HasLaw (fun z : ℤ ↦ z) (discreteMatrixKernel p 0) (discreteMatrixKernel p 0) := by
    refine ⟨by fun_prop, ?_⟩
    simp
  -- Proof comment: translation invariance moves the origin row to the row at the last history
  -- coordinate `h (Fin.last s)`.
  rw [historyStepKernel_apply p s h]
  simpa using
    (translatedStep_hasLaw_of_translationInvariantStepMatrix
      p hp (μ := discreteMatrixKernel p 0) (W := fun z : ℤ ↦ z) hid
      (h (Fin.last s))).map_eq

/-- If a history statistic `H` is independent of the fresh increment
`U`, then the joint law of `(H, H(last) + U)` is the composition product with
`historyStepKernel p s`. -/
private lemma historyNext_pairLaw_eq_compProd
    (p : ℤ → ℤ → ℝ≥0∞) {Ω' : Type v} [MeasurableSpace Ω'] (μ : Measure Ω')
    [IsFiniteMeasure μ] {s : ℕ} (H : Ω' → Fin (s + 1) → ℤ) (U : Ω' → ℤ)
    (hH_meas : Measurable H) (hU_meas : Measurable U)
    (hU_law : HasLaw U (discreteMatrixKernel p 0) μ)
    (hHU_indep : IndepFun H U μ) :
    μ.map (fun ω ↦ (H ω, H ω (Fin.last s) + U ω)) = μ.map H ⊗ₘ historyStepKernel p s := by
  let shiftPair : (Fin (s + 1) → ℤ) × ℤ → (Fin (s + 1) → ℤ) × ℤ :=
    fun z ↦ (z.1, z.1 (Fin.last s) + z.2)
  have hshiftPairMeas : Measurable shiftPair := by
    fun_prop
  have hHU_map :
      μ.map (fun ω ↦ (H ω, U ω)) = (μ.map H).prod (discreteMatrixKernel p 0) := by
    have hpair :=
      (indepFun_iff_map_prod_eq_prod_map_map
        (μ := μ) (f := H) (g := U) hH_meas.aemeasurable hU_meas.aemeasurable).mp hHU_indep
    simpa [hU_law.map_eq] using hpair
  -- Proof comment: rewrite the next state as a deterministic map of `(H, U)` and then move the
  -- map through the composition-product normal form of the joint law.
  calc
    μ.map (fun ω ↦ (H ω, H ω (Fin.last s) + U ω))
        = (μ.map (fun ω ↦ (H ω, U ω))).map shiftPair := by
            rw [Measure.map_map hshiftPairMeas (hH_meas.prodMk hU_meas)]
            rfl
    _ = ((μ.map H).prod (discreteMatrixKernel p 0)).map shiftPair := by
          rw [hHU_map]
    _ = μ.map H ⊗ₘ historyStepKernel p s := by
          ext t ht
          rw [Measure.map_apply hshiftPairMeas ht, Measure.prod_apply (hshiftPairMeas ht),
            (by
              unfold historyStepKernel
              exact Measure.compProd_apply ht :
                (μ.map H ⊗ₘ historyStepKernel p s) t =
                  ∫⁻ h, historyStepKernel p s h (Prod.mk h ⁻¹' t) ∂(μ.map H))]
          refine lintegral_congr_ae <| Filter.Eventually.of_forall fun h ↦ ?_
          simpa [historyStepKernel_apply p s h, shiftPair] using!
            (Measure.map_apply (μ := discreteMatrixKernel p 0)
              (f := fun z : ℤ ↦ h (Fin.last s) + z)
              (s := Prod.mk h ⁻¹' t) (by fun_prop)
              (measurableSet_preimage measurable_prodMk_left ht)).symm

/-- Conditioning the next direct random-walk state on the observed
history tuple gives the translated step-kernel row at the last observed position. -/
private lemma startRandomWalk_condDistrib_historyTuple_eq_transitionKernel
    (p : ℤ → ℤ → ℝ≥0∞) (hp : IsTranslationInvariantStepMatrix p)
    {Ω' : Type v} [MeasurableSpace Ω'] (Q : ProbabilityMeasure Ω') (Z : ℕ → Ω' → ℤ)
    (hZ_meas : ∀ n : ℕ, Measurable (Z n)) (hZ_indep : iIndepFun Z (Q : Measure Ω'))
    (hZ_law : ∀ n : ℕ, HasLaw (Z n) (discreteMatrixKernel p 0) (Q : Measure Ω'))
    (x : ℤ) (s : ℕ) :
    condDistrib (fun ω ↦ x + randomWalkProcess Z (s + 1) ω)
        (startRandomWalkHistoryTuple Z x s) (Q : Measure Ω') =ᵐ[
          (Q : Measure Ω').map (startRandomWalkHistoryTuple Z x s)]
      fun h ↦ discreteMatrixKernel p (h (Fin.last s)) := by
  let μ : Measure Ω' := (Q : Measure Ω')
  let H : Ω' → Fin (s + 1) → ℤ := startRandomWalkHistoryTuple Z x s
  let next : Ω' → ℤ := fun ω ↦ H ω (Fin.last s) + Z s ω
  have hH_meas : Measurable H := measurableStartRandomWalkHistoryTuple Z hZ_meas x s
  have hnext_meas : Measurable next := by
    -- Proof comment: `next` is the last history coordinate plus the fresh increment `Z s`.
    exact ((measurable_pi_apply (Fin.last s)).comp hH_meas).add (hZ_meas s)
  have hStepFinite : IsFiniteMeasure (discreteMatrixKernel p 0) := by
    rw [← (hZ_law 0).map_eq]
    infer_instance
  have h_indep :
      IndepFun H (Z s) μ :=
    startRandomWalkHistoryTuple_indep_increment Q Z hZ_meas hZ_indep x s
  have hpair :
      μ.map (fun ω ↦ (H ω, next ω)) = μ.map H ⊗ₘ historyStepKernel p s := by
    -- Proof comment: use the abstract pair-law helper instead of redoing the product-law
    -- computation inside the condDistrib theorem.
    simpa [μ, next] using
      historyNext_pairLaw_eq_compProd
        (p := p) (μ := μ) (H := H) (U := Z s) hH_meas (hZ_meas s) (hZ_law s) h_indep
  have hκFinite : IsFiniteKernel (historyStepKernel p s) := by
    refine ⟨(discreteMatrixKernel p 0) Set.univ, hStepFinite.measure_univ_lt_top, ?_⟩
    intro h
    rw [historyStepKernel_apply p s h, Measure.map_apply (by fun_prop) MeasurableSet.univ,
      Set.preimage_univ]
  have hcond :
      condDistrib next H μ =ᵐ[μ.map H] historyStepKernel p s :=
    @condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
      _ _ _ _ _ _ _ _ _ H next _ hH_meas hnext_meas _ hκFinite hpair
  have hresult :
      condDistrib next H μ =ᵐ[μ.map H] fun h ↦ discreteMatrixKernel p (h (Fin.last s)) := by
    exact hcond.trans <| Filter.Eventually.of_forall fun h ↦ historyStepKernel_row p hp s h
  -- Proof comment: unfold `next` back to the explicit direct random-walk state at time `s + 1`.
  have hnext_eq :
      next = fun ω ↦ x + randomWalkProcess Z (s + 1) ω := by
    funext ω
    simp [next, H, startRandomWalkHistoryTuple, randomWalkProcess_apply, Finset.sum_range_succ,
      add_left_comm, add_comm]
  simpa [μ, H, hnext_eq] using hresult

/-- Under the fixed-start embedding `ω ↦ (x, ω)`, the conditional law of the next state
given the product-start history agrees almost everywhere with the pulled-back conditional law. -/
private lemma productStartRandomWalkCondDistribMap
    {Ω' : Type v} [MeasurableSpace Ω'] (Q : ProbabilityMeasure Ω') (Z : ℕ → Ω' → ℤ)
    (hZ_meas : ∀ n : ℕ, Measurable (Z n)) (x : ℤ) (s : ℕ) :
    condDistrib (productStartRandomWalk Z (s + 1)) (productStartRandomWalkHistoryTuple Z s)
        (productStartRandomWalkMeasure Q x : Measure (ℤ × Ω')) =ᵐ[
          (Q : Measure Ω').map ((productStartRandomWalkHistoryTuple Z s) ∘ fun ω ↦ (x, ω))]
      condDistrib ((productStartRandomWalk Z (s + 1)) ∘ fun ω ↦ (x, ω))
        ((productStartRandomWalkHistoryTuple Z s) ∘ fun ω ↦ (x, ω)) (Q : Measure Ω') := by
  let μ : Measure (ℤ × Ω') := (productStartRandomWalkMeasure Q x : Measure (ℤ × Ω'))
  let H : (ℤ × Ω') → Fin (s + 1) → ℤ := productStartRandomWalkHistoryTuple Z s
  let next : (ℤ × Ω') → ℤ := productStartRandomWalk Z (s + 1)
  let f : Ω' → ℤ × Ω' := fun ω ↦ (x, ω)
  have hμ_map : μ = (Q : Measure Ω').map f := by
    -- Proof comment: the auxiliary start law is the pushforward of `Q` by `ω ↦ (x, ω)`.
    change ((Measure.dirac x).prod (Q : Measure Ω')) = (Q : Measure Ω').map f
    rw [Measure.dirac_prod]
  have hH_meas : Measurable H := by
    let times : Fin (s + 1) → ℕ := fun i ↦ i
    -- Proof comment: the auxiliary history tuple is coordinatewise measurable.
    simpa [H, productStartRandomWalkHistoryTuple, times] using!
      (measurable_historyTuple (productStartRandomWalk Z) times
        (measurable_productStartRandomWalk Z hZ_meas))
  have hnext_meas : Measurable next := measurable_productStartRandomWalk Z hZ_meas (s + 1)
  have hmap :=
    condDistrib_map (X := H) (Y := next) (ν := (Q : Measure Ω')) (f := f)
      hH_meas.aemeasurable hnext_meas.aemeasurable measurable_prodMk_left.aemeasurable
  have hmap' :
      condDistrib next H μ =ᵐ[(Q : Measure Ω').map (H ∘ f)]
        condDistrib (next ∘ f) (H ∘ f) (Q : Measure Ω') := by
    simpa [hμ_map] using hmap
  simpa [μ, H, next] using hmap'

/-- Given their histories through time `s`, the product-start and direct walks from `x`
have the same conditional law at time `s + 1` almost everywhere under the direct history law. -/
private lemma productStartRandomWalkCondDistribTransport
    {Ω' : Type v} [MeasurableSpace Ω'] (Q : ProbabilityMeasure Ω') (Z : ℕ → Ω' → ℤ)
    (hZ_meas : ∀ n : ℕ, Measurable (Z n)) (x : ℤ) (s : ℕ) :
    condDistrib (productStartRandomWalk Z (s + 1)) (productStartRandomWalkHistoryTuple Z s)
        (productStartRandomWalkMeasure Q x : Measure (ℤ × Ω')) =ᵐ[
          (Q : Measure Ω').map (startRandomWalkHistoryTuple Z x s)]
      condDistrib (fun ω ↦ x + randomWalkProcess Z (s + 1) ω)
        (startRandomWalkHistoryTuple Z x s) (Q : Measure Ω') := by
  have hmap := productStartRandomWalkCondDistribMap Q Z hZ_meas x s
  have hH_comp :
      ((productStartRandomWalkHistoryTuple Z s) ∘ fun ω ↦ (x, ω)) =
        startRandomWalkHistoryTuple Z x s := by
    -- Proof comment: evaluating the auxiliary history at `(x, ω)` recovers the direct walk
    -- history started from `x`.
    simpa using productStartRandomWalkHistoryTuple_comp_prodMk Z x s
  have hnext_comp :
      ((productStartRandomWalk Z (s + 1)) ∘ fun ω ↦ (x, ω)) =
        fun ω ↦ x + randomWalkProcess Z (s + 1) ω := by
    -- Proof comment: evaluating the auxiliary next state at `(x, ω)` recovers the direct walk.
    simpa using productStartRandomWalk_comp_prodMk Z x (s + 1)
  -- Proof comment: after the raw transport step, only the fixed-start normal forms remain.
  simpa [hH_comp, hnext_comp] using hmap

/-- The auxiliary-history pushforward under `δ_x ⊗ Q` agrees with the
direct history pushforward under `Q`. -/
private lemma map_startRandomWalkHistory_eq_productStart
    {Ω' : Type v} [MeasurableSpace Ω'] (Q : ProbabilityMeasure Ω') (Z : ℕ → Ω' → ℤ)
    (hZ_meas : ∀ n : ℕ, Measurable (Z n)) (x : ℤ) (s : ℕ) :
    (Q : Measure Ω').map (startRandomWalkHistoryTuple Z x s) =
      (productStartRandomWalkMeasure Q x : Measure (ℤ × Ω')).map
        (productStartRandomWalkHistoryTuple Z s) := by
  let μ : Measure (ℤ × Ω') := (productStartRandomWalkMeasure Q x : Measure (ℤ × Ω'))
  let H : (ℤ × Ω') → Fin (s + 1) → ℤ := productStartRandomWalkHistoryTuple Z s
  let f : Ω' → ℤ × Ω' := fun ω ↦ (x, ω)
  have hμ_map : μ = (Q : Measure Ω').map f := by
    -- Proof comment: the auxiliary start law is the pushforward of `Q` by the fixed-start map.
    change ((Measure.dirac x).prod (Q : Measure Ω')) = (Q : Measure Ω').map f
    rw [Measure.dirac_prod]
  have hH_meas : Measurable H := by
    let times : Fin (s + 1) → ℕ := fun i ↦ i
    -- Proof comment: record measurability once before using `Measure.map_map`.
    simpa [H, productStartRandomWalkHistoryTuple, times] using!
      (measurable_historyTuple (productStartRandomWalk Z) times
        (measurable_productStartRandomWalk Z hZ_meas))
  have hH_comp : H ∘ f = startRandomWalkHistoryTuple Z x s := by
    -- Proof comment: the fixed-start embedding identifies auxiliary and direct histories.
    simpa [H, f] using productStartRandomWalkHistoryTuple_comp_prodMk Z x s
  calc
    (Q : Measure Ω').map (startRandomWalkHistoryTuple Z x s)
      = (Q : Measure Ω').map (H ∘ f) := by rw [← hH_comp]
    _ = ((Q : Measure Ω').map f).map H := by
          symm
          rw [Measure.map_map]
          · exact hH_meas
          · exact measurable_prodMk_left
    _ = μ.map H := by rw [hμ_map]
    _ = (productStartRandomWalkMeasure Q x : Measure (ℤ × Ω')).map
          (productStartRandomWalkHistoryTuple Z s) := by
            simp [μ, H]

/-- The auxiliary walk has the same history-tuple conditional law as
the direct walk started from `x`. -/
private lemma productStartRandomWalk_condDistrib_historyTuple_eq_transitionKernel
    (p : ℤ → ℤ → ℝ≥0∞) (hp : IsTranslationInvariantStepMatrix p)
    {Ω' : Type v} [MeasurableSpace Ω'] (Q : ProbabilityMeasure Ω') (Z : ℕ → Ω' → ℤ)
    (hZ_meas : ∀ n : ℕ, Measurable (Z n)) (hZ_indep : iIndepFun Z (Q : Measure Ω'))
    (hZ_law : ∀ n : ℕ, HasLaw (Z n) (discreteMatrixKernel p 0) (Q : Measure Ω'))
    (x : ℤ) (s : ℕ) :
    condDistrib (productStartRandomWalk Z (s + 1)) (productStartRandomWalkHistoryTuple Z s)
        (productStartRandomWalkMeasure Q x : Measure (ℤ × Ω')) =ᵐ[
          (productStartRandomWalkMeasure Q x : Measure (ℤ × Ω')).map
            (productStartRandomWalkHistoryTuple Z s)]
      fun h ↦ discreteMatrixKernel p (h (Fin.last s)) := by
  let μ : Measure (ℤ × Ω') := (productStartRandomWalkMeasure Q x : Measure (ℤ × Ω'))
  let H : (ℤ × Ω') → Fin (s + 1) → ℤ := productStartRandomWalkHistoryTuple Z s
  have htransport :
      condDistrib (productStartRandomWalk Z (s + 1)) (productStartRandomWalkHistoryTuple Z s)
          (productStartRandomWalkMeasure Q x : Measure (ℤ × Ω')) =ᵐ[
            (Q : Measure Ω').map (startRandomWalkHistoryTuple Z x s)]
        condDistrib (fun ω ↦ x + randomWalkProcess Z (s + 1) ω)
          (startRandomWalkHistoryTuple Z x s) (Q : Measure Ω') :=
    productStartRandomWalkCondDistribTransport Q Z hZ_meas x s
  have hsource :
      condDistrib (fun ω ↦ x + randomWalkProcess Z (s + 1) ω)
          (startRandomWalkHistoryTuple Z x s) (Q : Measure Ω') =ᵐ[
            (Q : Measure Ω').map (startRandomWalkHistoryTuple Z x s)]
        fun h ↦ discreteMatrixKernel p (h (Fin.last s)) :=
    startRandomWalk_condDistrib_historyTuple_eq_transitionKernel
      p hp Q Z hZ_meas hZ_indep hZ_law x s
  have hcond_aux :
      condDistrib (productStartRandomWalk Z (s + 1)) (productStartRandomWalkHistoryTuple Z s)
          (productStartRandomWalkMeasure Q x : Measure (ℤ × Ω')) =ᵐ[
            (Q : Measure Ω').map (startRandomWalkHistoryTuple Z x s)]
        fun h ↦ discreteMatrixKernel p (h (Fin.last s)) :=
    htransport.trans hsource
  have hfilter :
      (Q : Measure Ω').map (startRandomWalkHistoryTuple Z x s) = μ.map H :=
    map_startRandomWalkHistory_eq_productStart Q Z hZ_meas x s
  simpa [μ, H, hfilter] using hcond_aux

/-- Under `δ_x ⊗ Q`, the conditional probability of the next state given the generated history
is given by the transition row at the current state. -/
lemma productStartRandomWalk_oneStepConditionalProb_eq_transitionKernel
    (p : ℤ → ℤ → ℝ≥0∞) (hp : IsTranslationInvariantStepMatrix p)
    {Ω' : Type v} [MeasurableSpace Ω'] (Q : ProbabilityMeasure Ω') (Z : ℕ → Ω' → ℤ)
    (hZ_meas : ∀ n : ℕ, Measurable (Z n)) (hZ_indep : iIndepFun Z (Q : Measure Ω'))
    (hZ_law : ∀ n : ℕ, HasLaw (Z n) (discreteMatrixKernel p 0) (Q : Measure Ω')) :
    ∀ x : ℤ, ∀ ⦃A : Set ℤ⦄, MeasurableSet A → ∀ s : ℕ,
      (productStartRandomWalkMeasure Q x)⟦(productStartRandomWalk Z (s + 1)) ⁻¹' A |
          generatedFiltrationSpace (productStartRandomWalk Z) s⟧
        =ᵐ[(productStartRandomWalkMeasure Q x : Measure (ℤ × Ω'))]
          fun ω ↦ ((discreteMatrixKernel p) (productStartRandomWalk Z s ω)).real A := by
  intro x A hA s
  let μ : Measure (ℤ × Ω') := (productStartRandomWalkMeasure Q x : Measure (ℤ × Ω'))
  let H : (ℤ × Ω') → Fin (s + 1) → ℤ := productStartRandomWalkHistoryTuple Z s
  let next : (ℤ × Ω') → ℤ := productStartRandomWalk Z (s + 1)
  have hH_meas : Measurable H := by
    let times : Fin (s + 1) → ℕ := fun i ↦ i
    -- Proof comment: the history tuple is measurable because each auxiliary coordinate is.
    simpa [H, productStartRandomWalkHistoryTuple, times] using!
      (measurable_historyTuple (productStartRandomWalk Z) times
        (measurable_productStartRandomWalk Z hZ_meas))
  have hnext_meas : Measurable next := measurable_productStartRandomWalk Z hZ_meas (s + 1)
  have hcond :
      condDistrib next H μ =ᵐ[μ.map H]
        fun h ↦ discreteMatrixKernel p (h (Fin.last s)) := by
    -- Route correction: use the dedicated auxiliary-history conditional-law theorem instead of
    -- composing `condDistrib_map` transport and conditional-expectation conversion here.
    simpa [μ, H] using
      productStartRandomWalk_condDistrib_historyTuple_eq_transitionKernel
        p hp Q Z hZ_meas hZ_indep hZ_law x s
  have hcondexp :
      μ⟦next ⁻¹' A | MeasurableSpace.comap H inferInstance⟧ =ᵐ[μ]
        fun ω ↦ (condDistrib next H μ (H ω)).real A := by
    -- Proof comment: identify the conditional probability with the conditional-distribution
    -- kernel evaluated at the history tuple.
    simpa using
      (condDistrib_ae_eq_condExp (μ := μ) (X := H) (Y := next)
        hH_meas hnext_meas hA).symm
  have hcond_comp :
      (fun ω ↦ (condDistrib next H μ (H ω)).real A) =ᵐ[μ]
        fun ω ↦ ((discreteMatrixKernel p) (productStartRandomWalk Z s ω)).real A := by
    filter_upwards [ae_eq_comp hH_meas.aemeasurable hcond] with ω hω
    simpa [H, productStartRandomWalkHistoryTuple] using
      congrArg (fun ν : Measure ℤ ↦ ν.real A) hω
  rw [generatedFiltrationSpace_productStartRandomWalk_eq_historyTupleComap (Z := Z) (s := s)]
  exact hcondexp.trans hcond_comp

/-- Measurable independent increments with the origin-row law of a translation-invariant
stochastic matrix `p` give a product-start walk realizing the powers of `discreteMatrixKernel p`. -/
lemma productStartRandomWalk_isMarkovProcessRealization
    (p : ℤ → ℤ → ℝ≥0∞) (hp_stochastic : IsStochasticMatrix p)
    (hp : IsTranslationInvariantStepMatrix p)
    {Ω' : Type v} [MeasurableSpace Ω'] (Q : ProbabilityMeasure Ω') (Z : ℕ → Ω' → ℤ)
    (hZ_meas : ∀ n : ℕ, Measurable (Z n))
    (hZ_indep : iIndepFun Z (Q : Measure Ω'))
    (hZ_law : ∀ n : ℕ, HasLaw (Z n) (discreteMatrixKernel p 0) (Q : Measure Ω')) :
    IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n)
      (productStartRandomWalkMeasure Q) (productStartRandomWalk Z) := by
  exact @isMarkovProcessRealization_of_oneStepKernel ℤ _ (ℤ × Ω') _
    (discreteMatrixKernel p) (discreteMatrixKernel_isMarkovKernel p hp_stochastic)
    (productStartRandomWalkMeasure Q) (productStartRandomWalk Z)
    (measurable_productStartRandomWalk Z hZ_meas)
    (productStartRandomWalk_initial Q Z)
    (productStartRandomWalk_oneStepConditionalProb_eq_transitionKernel
      p hp Q Z hZ_meas hZ_indep hZ_law)

/-- A translation-invariant chain has the same finite-dimensional laws
as a direct partial-sum walk with i.i.d. increments of law `p(0, ·)`. -/
theorem exists_directRandomWalk_of_translationInvariant
    (p : ℤ → ℤ → ℝ≥0∞) (hp_stochastic : IsStochasticMatrix p)
    (hp : IsTranslationInvariantStepMatrix p)
    (P : ℤ → ProbabilityMeasure Ω) (X : ℕ → Ω → ℤ) (x : ℤ)
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X] :
    ∃ (Ω' : Type v), ∃ _ : MeasurableSpace Ω', ∃ Q : ProbabilityMeasure Ω', ∃ Z : ℕ → Ω' → ℤ,
      iIndepFun Z (Q : Measure Ω') ∧
        (∀ n : ℕ,
          HasLaw (Z n) (discreteMatrixKernel p 0) (Q : Measure Ω')) ∧
        ∀ {n : ℕ} (times : Fin (n + 1) → ℕ), times 0 = 0 → StrictMono times →
          (P x : Measure Ω).map (fun ω i ↦ X (times i) ω) =
            (Q : Measure Ω').map
              (fun ω i ↦ x + randomWalkProcess Z (times i) ω) := by
  have hprob : IsProbabilityMeasure (discreteMatrixKernel p 0) :=
    (discreteMatrixKernel_isMarkovKernel p hp_stochastic).isProbabilityMeasure 0
  obtain ⟨Ω', hΩ', Q, Zlift, hZ_meas, hZ_law, hZ_indep, hQ_prob⟩ :=
    @ProbabilityTheory.exists_iid (ULift.{v} ℕ) ℤ _ (discreteMatrixKernel p 0) hprob
  let Qprob : ProbabilityMeasure Ω' := ⟨Q, hQ_prob⟩
  let Z : ℕ → Ω' → ℤ := fun n ω ↦ Zlift ⟨n⟩ ω
  have hZ_meas' : ∀ n : ℕ, Measurable (Z n) := by
    intro n
    simpa [Z] using hZ_meas ⟨n⟩
  have hZ_law_prob : ∀ n : ℕ, HasLaw (Z n) (discreteMatrixKernel p 0) (Qprob : Measure Ω') := by
    intro n
    simpa [Z, Qprob] using hZ_law ⟨n⟩
  have hZ_indep_prob : iIndepFun Z (Qprob : Measure Ω') := by
    simpa [Z, Qprob] using
      hZ_indep.precomp (g := fun n : ℕ ↦ (⟨n⟩ : ULift ℕ)) (by
        intro i j hij
        simpa using congrArg ULift.down hij)
  have hproductTuple :
      ∀ {n : ℕ} (times : Fin (n + 1) → ℕ),
        (productStartRandomWalkMeasure Qprob x : Measure (ℤ × Ω')).map
            (fun s i ↦ productStartRandomWalk Z (times i) s) =
          (Qprob : Measure Ω').map (fun ω i ↦ x + randomWalkProcess Z (times i) ω) := by
    intro n times
    exact productStartRandomWalk_map_eq_directRandomWalkTuple Qprob Z hZ_meas' x times
  refine ⟨Ω', hΩ', Qprob, Z, hZ_indep_prob, hZ_law_prob, ?_⟩
  intro n times htimes_zero htimes_mono
  have haux :
      IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n)
        (productStartRandomWalkMeasure Qprob) (productStartRandomWalk Z) :=
    productStartRandomWalk_isMarkovProcessRealization
      p hp_stochastic hp Qprob Z hZ_meas' hZ_indep_prob hZ_law_prob
  -- Route correction: instead of rebuilding tuple uniqueness locally, compare the original chain
  -- with the auxiliary product-space realization via the earlier one-step-kernel owner theorem,
  -- then rewrite the auxiliary tuple to the direct partial-sum walk.
  calc
    (P x : Measure Ω).map (fun ω i ↦ X (times i) ω)
      = (productStartRandomWalkMeasure Qprob x : Measure (ℤ × Ω')).map
          (fun s i ↦ productStartRandomWalk Z (times i) s) := by
            exact @finiteDimensionalDistribution_eq_of_same_matrixKernel
              ℤ _ _ Ω _ (ℤ × Ω') _ p P (productStartRandomWalkMeasure Qprob)
              X (productStartRandomWalk Z) inferInstance haux x n times htimes_zero htimes_mono
    _ = (Qprob : Measure Ω').map (fun ω i ↦ x + randomWalkProcess Z (times i) ω) := by
          exact hproductTuple times

-- Proof sketch: realize the chain with transition matrix `p` through its owner abstraction
-- `IsMarkovProcessRealization`, sample i.i.d. increments with common law given by the row at the
-- origin, and drive the random maps `R_n(y) = y + Z_n`. The resulting trajectory has the same
-- transition semigroup as `X`, so the finite-dimensional distributions agree.
/-- If a discrete-time Markov chain on `ℤ` has translation-invariant transition
matrix `p`, then for every starting state `x` it has the same finite-dimensional distributions as
the chain driven by i.i.d. increments with common law the row `p(0, ·)`, realized through the
random maps `R_n(y) = y + Z_n`. -/
theorem exists_randomMappingWalk_of_translationInvariant
    (p : ℤ → ℤ → ℝ≥0∞) (hp_stochastic : IsStochasticMatrix p)
    (hp : IsTranslationInvariantStepMatrix p)
    (P : ℤ → ProbabilityMeasure Ω) (X : ℕ → Ω → ℤ) (x : ℤ)
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X] :
    ∃ (Ω' : Type v), ∃ _ : MeasurableSpace Ω', ∃ Q : ProbabilityMeasure Ω', ∃ Z : ℕ → Ω' → ℤ,
      iIndepFun Z (Q : Measure Ω') ∧
        (∀ n : ℕ,
          HasLaw (Z n) (discreteMatrixKernel p 0) (Q : Measure Ω')) ∧
        ∀ {n : ℕ} (times : Fin (n + 1) → ℕ), times 0 = 0 → StrictMono times →
          (P x : Measure Ω).map (fun ω i ↦ X (times i) ω) =
            (Q : Measure Ω').map
              (fun ω i ↦ stochasticMatrixTrajectory (fun k ω' y ↦ y + Z k ω') x (times i) ω) := by
  obtain ⟨Ω', hΩ', Q, Z, hZ_indep, hZ_law, hdirect⟩ :=
    exists_directRandomWalk_of_translationInvariant
      p hp_stochastic hp P X x
  refine ⟨Ω', hΩ', Q, Z, hZ_indep, hZ_law, ?_⟩
  intro n times htimes_zero htimes_mono
  -- Proof comment: first use the direct partial-sum representation, then rewrite each coordinate
  -- into the public stochastic-matrix trajectory form.
  calc
    (P x : Measure Ω).map (fun ω i ↦ X (times i) ω)
      = (Q : Measure Ω').map (fun ω i ↦ x + randomWalkProcess Z (times i) ω) := by
          exact hdirect (times := times) htimes_zero htimes_mono
    _ = (Q : Measure Ω').map
          (fun ω i ↦ stochasticMatrixTrajectory (fun k ω' y ↦ y + Z k ω') x (times i) ω) := by
          exact directRandomWalkTuple_map_eq_stochasticMatrixTrajectory Q Z x times

end ProbabilityTheory

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.Rademacher
public import ReasLib.Probability.Process.LocalTime
public import ReasLib.Probability.RandomWalk.PartialSum
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import ReasLib.Probability.PMF.Uniform
import Mathlib.Tactic.NormNum

/-!
# Absolute displacement and local time of the simple random walk

The walk starts at zero and takes independent steps with the symmetric
Rademacher law. Its position at time `n` has the law of a sum of `n`
independent signs.

The expected absolute position at time `n` equals the expected local
time at zero before `n`, hence the sum of the return probabilities over
those times. Odd times contribute zero and the even times give normalized
central binomial coefficients.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 10.
-/

public section

open MeasureTheory
open scoped BigOperators ProbabilityTheory ENNReal

namespace ProbabilityTheory.SimpleRandomWalk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}

/-- For a walk starting at zero with Rademacher increment laws, each position is
almost everywhere measurable. -/
theorem aemeasurable_position
    (hX_zero : X 0 = 0)
    (hX_law : ∀ n, HasLaw (fun ω ↦ X (n + 1) ω - X n ω) rademacherMeasure P)
    (n : ℕ) : AEMeasurable (X n) P := by
  induction n with
  | zero =>
      -- Proof comment: the walk starts from the constant zero path.
      exact hX_zero.symm ▸ (measurable_const.aemeasurable : AEMeasurable (fun _ : Ω ↦ (0 : ℤ)) P)
  | succ n ih =>
      -- Proof comment: recover `X (n + 1)` by adding the `n`th increment to the current
      -- position.
      refine AEMeasurable.congr (ih.add (hX_law n).aemeasurable) ?_
      filter_upwards with ω
      change X n ω + (X (n + 1) ω - X n ω) = X (n + 1) ω
      omega

/-- For an integer walk starting at zero with Rademacher increment laws, each real-cast
position is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_position_real
    (hX_zero : X 0 = 0)
    (hX_law : ∀ n, HasLaw (fun ω ↦ X (n + 1) ω - X n ω) rademacherMeasure P) :
    ∀ n, AEStronglyMeasurable (fun ω ↦ (X n ω : ℝ)) P := by
  intro n
  exact Int.cast_continuous.comp_aestronglyMeasurable
    (aemeasurable_position hX_zero hX_law n).aestronglyMeasurable

/-- If every `Y n` has the symmetric Rademacher law, each one-step increment of the
partial-sum walk of `Y` has that law. -/
theorem hasLaw_partialSum_increment
    (P : Measure Ω) (Y : ℕ → Ω → ℤ)
    (hY_law : ∀ n, HasLaw (Y n) rademacherMeasure P) (n : ℕ) :
    HasLaw (fun ω ↦ randomWalkProcess Y (n + 1) ω - randomWalkProcess Y n ω)
      rademacherMeasure P := by
  refine (hY_law n).congr ?_
  exact Filter.Eventually.of_forall fun ω ↦ randomWalkProcess_increment Y n ω

/-- The zero-based partial-sum walk of jointly independent Rademacher steps has independent
increments, and each one-step increment again has the symmetric Rademacher law. -/
theorem hasIndepIncrements_and_hasLaw_partialSum
    (P : Measure Ω) (Y : ℕ → Ω → ℤ)
    (hY_indep : iIndepFun Y P)
    (hY_law : ∀ n, HasLaw (Y n) rademacherMeasure P) :
    HasIndepIncrements (randomWalkProcess Y) P ∧
      ∀ n, HasLaw (fun ω ↦ randomWalkProcess Y (n + 1) ω - randomWalkProcess Y n ω)
        rademacherMeasure P := by
  constructor
  · exact randomWalkProcess_hasIndepIncrements P Y hY_indep fun n ↦ (hY_law n).aemeasurable
  · exact hasLaw_partialSum_increment P Y hY_law

/-- For a walk starting at zero with Rademacher increment laws, the indicator of a return
to zero at time `n` is integrable. -/
private theorem integrable_zeroReturnIndicator
    (hX_zero : X 0 = 0)
    (hX_law : ∀ n, HasLaw (fun ω ↦ X (n + 1) ω - X n ω) rademacherMeasure P)
    (n : ℕ) :
    Integrable (fun ω ↦ if X n ω = 0 then (1 : ℝ) else 0) P := by
  -- Proof comment: rewrite the zero-return test as an indicator on the null-measurable return
  -- set, then replace that set by its measurable hull `toMeasurable`.
  let s : Set Ω := {ω | X n ω = 0}
  have hXn_ae : AEMeasurable (X n) P :=
    aemeasurable_position (P := P) (X := X) (hX_zero := hX_zero) (hX_law := hX_law) n
  have hs : NullMeasurableSet s P := by
    change NullMeasurableSet (X n ⁻¹' ({0} : Set ℤ)) P
    exact hXn_ae.nullMeasurableSet_preimage (measurableSet_singleton _)
  have hEq : (fun ω ↦ if X n ω = 0 then (1 : ℝ) else 0) = s.indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω
    by_cases hω : X n ω = 0 <;> simp [s, hω]
  have hIndicator :
      s.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P]
        (toMeasurable P s).indicator (fun _ ↦ (1 : ℝ)) := by
    simpa using
      (indicator_ae_eq_of_ae_eq_set
        (μ := P) (f := fun _ : Ω ↦ (1 : ℝ)) hs.toMeasurable_ae_eq.symm)
  have hToMeasurableFinite : P (toMeasurable P s) ≠ ∞ := by
    have hUniv : P Set.univ = 1 := (hX_law 0).isProbabilityMeasure.measure_univ
    have hle : P (toMeasurable P s) ≤ 1 := by
      calc
        P (toMeasurable P s) ≤ P Set.univ := measure_mono (Set.subset_univ (toMeasurable P s))
        _ = 1 := hUniv
    exact ne_of_lt (lt_of_le_of_lt hle (by simp))
  rw [hEq]
  exact ((integrableOn_const (s := toMeasurable P s) hToMeasurableFinite).integrable_indicator
    (measurableSet_toMeasurable P s)).congr hIndicator.symm

/-- The integral of the return-event indicator is the corresponding
return probability. -/
private theorem integral_zeroReturnIndicator_eq_prob
    (hX_zero : X 0 = 0)
    (hX_law : ∀ n, HasLaw (fun ω ↦ X (n + 1) ω - X n ω) rademacherMeasure P)
    (n : ℕ) :
    ∫ ω, (if X n ω = 0 then (1 : ℝ) else 0) ∂P = P.real {ω | X n ω = 0} := by
  -- Proof comment: pass from the null-measurable return set to its measurable hull, where
  -- `integral_indicator_one` computes the integral exactly.
  let s : Set Ω := {ω | X n ω = 0}
  have hXn_ae : AEMeasurable (X n) P :=
    aemeasurable_position (P := P) (X := X) (hX_zero := hX_zero) (hX_law := hX_law) n
  have hs : NullMeasurableSet s P := by
    change NullMeasurableSet (X n ⁻¹' ({0} : Set ℤ)) P
    exact hXn_ae.nullMeasurableSet_preimage (measurableSet_singleton _)
  have hEq : (fun ω ↦ if X n ω = 0 then (1 : ℝ) else 0) = s.indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω
    by_cases hω : X n ω = 0 <;> simp [s, hω]
  have hIndicator :
      s.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P]
        (toMeasurable P s).indicator (fun _ ↦ (1 : ℝ)) := by
    simpa using
      (indicator_ae_eq_of_ae_eq_set
        (μ := P) (f := fun _ : Ω ↦ (1 : ℝ)) hs.toMeasurable_ae_eq.symm)
  calc
    ∫ ω, (if X n ω = 0 then (1 : ℝ) else 0) ∂P
        = ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
            rw [hEq]
    _ = ∫ ω, (toMeasurable P s).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
          exact integral_congr_ae hIndicator
    _ = P.real (toMeasurable P s) := by
          exact integral_indicator_one (μ := P) (measurableSet_toMeasurable P s)
    _ = P.real s := by
          simp [Measure.real, measure_toMeasurable]

/-- For a walk starting at zero with Rademacher increment laws, local time at zero
is integrable at each fixed time. -/
theorem integrable_localTimeAtZero
    (hX_zero : X 0 = 0)
    (hX_law : ∀ n, HasLaw (fun ω ↦ X (n + 1) ω - X n ω) rademacherMeasure P)
    (n : ℕ) :
    Integrable (fun ω ↦ localTimeAtZero X n ω) P := by
  induction n with
  | zero =>
      -- Proof comment: the local time starts from the zero function.
      simp [localTimeAtZero, BorelCantelli.process]
  | succ n ih =>
      -- Proof comment: one more step adds the zero-return indicator at time `n`.
      rw [localTimeAtZero_succ]
      exact ih.add
        (integrable_zeroReturnIndicator (P := P) (X := X)
          (hX_zero := hX_zero) (hX_law := hX_law) n)

-- Proof sketch: expand the local time by the recursion
-- `localTimeAtZero_succ`, integrate the added indicator, and identify that
-- integral with the return probability `P[X_n = 0]`.
/-- For a walk starting at zero with Rademacher increment laws, the expected local time
at zero is the sum of the return probabilities at the earlier times. -/
theorem integral_localTimeAtZero_eq_sum_returns
    (hX_zero : X 0 = 0)
    (hX_law : ∀ n, HasLaw (fun ω ↦ X (n + 1) ω - X n ω) rademacherMeasure P)
    (n : ℕ) :
    ∫ ω, localTimeAtZero X n ω ∂P =
      ∑ i ∈ Finset.range n, P.real {ω | X i ω = 0} := by
  induction n with
  | zero =>
      -- Proof comment: both the local time and the finite return-probability sum vanish at
      -- time `0`.
      simp [localTimeAtZero, BorelCantelli.process]
  | succ n ih =>
      -- Proof comment: the recursion for local time adds exactly the return indicator at time
      -- `n`, whose integral is the return probability.
      rw [localTimeAtZero_succ, integral_add
        (integrable_localTimeAtZero (P := P) (X := X) (hX_zero := hX_zero) (hX_law := hX_law) n)
        (integrable_zeroReturnIndicator (P := P) (X := X) (hX_zero := hX_zero)
          (hX_law := hX_law) n),
        ih, Finset.sum_range_succ,
        integral_zeroReturnIndicator_eq_prob (P := P) (X := X)
          (hX_zero := hX_zero) (hX_law := hX_law) n]

/-- For a symmetric simple random walk, if the path coordinates `X n` are measurable, then the
expected local time at `0` is the finite sum of the return probabilities before time `n`. -/
private theorem integral_localTimeAtZero_eq_sum_returns_of_measurable
    (hX_zero : X 0 = 0)
    (hX_indep : iIndepFun (fun n ω ↦ X (n + 1) ω - X n ω) P)
    (hX_law : ∀ n, HasLaw (fun ω ↦ X (n + 1) ω - X n ω) rademacherMeasure P)
    (hX_meas : ∀ n, Measurable (X n)) (n : ℕ) :
    ∫ ω, localTimeAtZero X n ω ∂P =
      ∑ i ∈ Finset.range n, P.real {ω | X i ω = 0} := by
  clear hX_zero hX_indep
  exact @ProbabilityTheory.integral_localTimeAtZero_eq_sum_returns_of_measurable
    Ω _ P X (hX_law 0).isFiniteMeasure hX_meas n

/-- The first `n` independent Rademacher increments have the `n`-fold product
of the Rademacher measure as their joint law. -/
theorem hasLaw_incrementPrefix
    (hX_zero : X 0 = 0)
    (hX_indep : iIndepFun (fun n ω ↦ X (n + 1) ω - X n ω) P)
    (hX_law : ∀ n, HasLaw (fun ω ↦ X (n + 1) ω - X n ω) rademacherMeasure P)
    (n : ℕ) :
    HasLaw (fun ω ↦ fun i : Fin n ↦ X (i.1 + 1) ω - X i.1 ω)
      (Measure.pi fun _ : Fin n ↦ rademacherMeasure) P := by
  clear hX_zero
  refine ⟨?_, ?_⟩
  · -- Proof comment: package the coordinatewise increment measurability into the finite vector map.
    exact AEMeasurable.of_eval fun i : Fin n ↦ (hX_law i).aemeasurable
  · have hPrefixIndep : iIndepFun (fun i : Fin n ↦ fun ω ↦ X (i.1 + 1) ω - X i.1 ω) P := by
      -- Proof comment: restrict the independent increment family along `Fin.val`.
      simpa using hX_indep.precomp Fin.val_injective
    have hMapEq :
        P.map (fun ω ↦ fun i : Fin n ↦ X (i.1 + 1) ω - X i.1 ω) =
          Measure.pi (fun i : Fin n ↦ P.map (fun ω ↦ X (i.1 + 1) ω - X i.1 ω)) := by
      exact iIndepFun.map_fun_eq_pi_map (fun i : Fin n ↦ (hX_law i).aemeasurable) hPrefixIndep
    rw [hMapEq]
    -- Proof comment: each coordinate marginal is exactly the symmetric Rademacher law.
    congr 1
    funext i
    exact (hX_law i).map_eq

/-- The position `X n` is the telescoping sum of the first `n`
increments. -/
private theorem position_eq_sum_increments
    (hX_zero : X 0 = 0)
    (hX_indep : iIndepFun (fun n ω ↦ X (n + 1) ω - X n ω) P)
    (hX_law : ∀ n, HasLaw (fun ω ↦ X (n + 1) ω - X n ω) rademacherMeasure P)
    (n : ℕ) :
    (fun ω ↦ X n ω) = fun ω ↦ ∑ i : Fin n, (X (i.1 + 1) ω - X i.1 ω) := by
  clear hX_indep hX_law
  funext ω
  induction n with
  | zero =>
      -- Proof comment: the empty telescoping sum matches the prescribed starting point `X 0 = 0`.
      simp [hX_zero]
  | succ n ih =>
      -- Proof comment: split off the last increment and use the induction hypothesis on the
      -- prefix sum.
      have hsum :
          (∑ i : Fin (n + 1), (X (i.1 + 1) ω - X i.1 ω)) =
            Finset.sum (Finset.range (n + 1)) (fun i ↦ X (i + 1) ω - X i ω) := by
              simpa using
                (Fin.sum_univ_eq_sum_range (n := n + 1) (f := fun i ↦ X (i + 1) ω - X i ω))
      calc
        X (n + 1) ω = X n ω + (X (n + 1) ω - X n ω) := by omega
        _ = (∑ i : Fin n, (X (i.1 + 1) ω - X i.1 ω)) + (X (n + 1) ω - X n ω) := by
              rw [ih]
        _ = Finset.sum (Finset.range n) (fun i ↦ X (i + 1) ω - X i ω) + (X (n + 1) ω - X n ω) := by
              rw [← Fin.sum_univ_eq_sum_range]
        _ = Finset.sum (Finset.range (n + 1)) (fun i ↦ X (i + 1) ω - X i ω) := by
              rw [Finset.sum_range_succ]
        _ = (∑ i : Fin (n + 1), (X (i.1 + 1) ω - X i.1 ω)) := by
              simpa using hsum.symm

/-- The position `X n` is the pushforward of the coordinate-sum map on
the first `n` symmetric increments. -/
theorem hasLaw_position_sum
    (hX_zero : X 0 = 0)
    (hX_indep : iIndepFun (fun n ω ↦ X (n + 1) ω - X n ω) P)
    (hX_law : ∀ n, HasLaw (fun ω ↦ X (n + 1) ω - X n ω) rademacherMeasure P)
    (n : ℕ) :
    HasLaw (X n)
      (Measure.map (fun z : Fin n → ℤ ↦ ∑ i, z i)
        (Measure.pi fun _ : Fin n ↦ rademacherMeasure)) P := by
  let μn : Measure (Fin n → ℤ) := Measure.pi fun _ : Fin n ↦ rademacherMeasure
  have hSum :
      HasLaw (fun z : Fin n → ℤ ↦ ∑ i, z i)
        (Measure.map (fun z : Fin n → ℤ ↦ ∑ i, z i) μn) μn := by
    -- Proof comment: the coordinate-sum map has its own pushforward law by definition.
    exact ⟨(measurable_of_countable _).aemeasurable, rfl⟩
  have hComp :
      HasLaw (fun ω ↦ ∑ i : Fin n, (X (i.1 + 1) ω - X i.1 ω))
        (Measure.map (fun z : Fin n → ℤ ↦ ∑ i, z i) μn) P :=
    ProbabilityTheory.HasLaw.fun_comp hSum
      (hasLaw_incrementPrefix
        (P := P) (X := X) (hX_zero := hX_zero) (hX_indep := hX_indep) (hX_law := hX_law) n)
  -- Proof comment: rewrite the telescoping sum back to the position `X n`.
  exact hComp.congr
    (Filter.EventuallyEq.of_eq
      (position_eq_sum_increments hX_zero hX_indep hX_law n))

/-- The position `X n` has the same law as the Boolean-cube sign sum
`∑ i, (if b i then 1 else -1)`. -/
theorem hasLaw_position_boolSum
    (hX_zero : X 0 = 0)
    (hX_indep : iIndepFun (fun n ω ↦ X (n + 1) ω - X n ω) P)
    (hX_law : ∀ n, HasLaw (fun ω ↦ X (n + 1) ω - X n ω) rademacherMeasure P)
    (n : ℕ) :
    HasLaw (X n)
      (Measure.map (fun b : Fin n → Bool ↦ ∑ i, (if b i then (1 : ℤ) else -1))
        (Measure.pi fun _ : Fin n ↦ ((PMF.uniformOnFintype Bool).toMeasure))) P := by
  let cube : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ ((PMF.uniformOnFintype Bool).toMeasure)
  let signVec : (Fin n → Bool) → Fin n → ℤ := fun b i ↦ if b i then (1 : ℤ) else -1
  let sumVec : (Fin n → ℤ) → ℤ := fun z ↦ ∑ i, z i
  have hsignVec_meas : Measurable signVec := measurable_of_countable signVec
  have hsumVec_meas : Measurable sumVec := measurable_of_countable sumVec
  have hPrefix :=
    hasLaw_position_sum
      (P := P) (X := X) (hX_zero := hX_zero) (hX_indep := hX_indep) (hX_law := hX_law) n
  refine ⟨hPrefix.aemeasurable, ?_⟩
  -- Proof comment: replace the increment-product law by the Boolean-cube sign model and then
  -- collapse the composed pushforward.
  calc
    P.map (X n) = Measure.map sumVec (Measure.pi fun _ : Fin n ↦ rademacherMeasure) := by
      simpa [sumVec] using hPrefix.map_eq
    _ = Measure.map sumVec (Measure.map signVec cube) := by
          exact congrArg (fun ν : Measure (Fin n → ℤ) ↦ Measure.map sumVec ν)
            (by simpa [cube, signVec] using pi_rademacherMeasure_eq_map_uniformBool (n := n))
    _ = Measure.map (sumVec ∘ signVec) cube := by
          rw [Measure.map_map hsumVec_meas hsignVec_meas]
    _ = Measure.map (fun b : Fin n → Bool ↦ ∑ i, (if b i then (1 : ℤ) else -1)) cube := by
          rfl

/-- The expectation of `|X n|` can be rewritten as a finite integral over
the Boolean cube. -/
private theorem integral_abs_eq_boolSum
    (hX_zero : X 0 = 0)
    (hX_indep : iIndepFun (fun n ω ↦ X (n + 1) ω - X n ω) P)
    (hX_law : ∀ n, HasLaw (fun ω ↦ X (n + 1) ω - X n ω) rademacherMeasure P)
    (n : ℕ) :
    ∫ ω, |(X n ω : ℝ)| ∂P =
      ∫ b : Fin n → Bool, |((∑ i, (if b i then (1 : ℤ) else -1) : ℤ) : ℝ)|
        ∂(Measure.pi fun _ : Fin n ↦ ((PMF.uniformOnFintype Bool).toMeasure)) := by
  let cube : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ ((PMF.uniformOnFintype Bool).toMeasure)
  let signSum : (Fin n → Bool) → ℤ := fun b ↦ ∑ i, (if b i then (1 : ℤ) else -1)
  have hsignSum_meas : Measurable signSum := measurable_of_countable signSum
  have habs_meas : AEStronglyMeasurable (fun z : ℤ ↦ |(z : ℝ)|) (Measure.map signSum cube) := by
    exact (measurable_of_countable (fun z : ℤ ↦ |(z : ℝ)|)).aestronglyMeasurable
  have hLaw :=
    hasLaw_position_boolSum
      (P := P) (X := X) (hX_zero := hX_zero) (hX_indep := hX_indep) (hX_law := hX_law) n
  calc
    ∫ ω, |(X n ω : ℝ)| ∂P = ∫ z : ℤ, |(z : ℝ)| ∂(Measure.map signSum cube) := by
            -- Proof comment: transport the scalar observable `z ↦ |z|` through the law of `X n`.
            simpa [cube, signSum, Function.comp] using
              (hLaw.integral_comp (f := fun z : ℤ ↦ |(z : ℝ)|) habs_meas)
    _ = ∫ b : Fin n → Bool, |((signSum b : ℤ) : ℝ)| ∂cube := by
          -- Proof comment: compute the pushforward integral back on the Boolean cube.
          simpa [cube] using
            (integral_map (μ := cube) (φ := signSum) (f := fun z : ℤ ↦ |(z : ℝ)|)
              hsignSum_meas.aemeasurable habs_meas)
    _ = ∫ b : Fin n → Bool, |((∑ i, (if b i then (1 : ℤ) else -1) : ℤ) : ℝ)|
          ∂(Measure.pi fun _ : Fin n ↦ ((PMF.uniformOnFintype Bool).toMeasure)) := by
          rfl

/-- The return event `{X n = 0}` can be rewritten as the zero-sum event
on the Boolean cube. -/
theorem returnProbability_eq_boolSum_zero
    (hX_zero : X 0 = 0)
    (hX_indep : iIndepFun (fun n ω ↦ X (n + 1) ω - X n ω) P)
    (hX_law : ∀ n, HasLaw (fun ω ↦ X (n + 1) ω - X n ω) rademacherMeasure P)
    (n : ℕ) :
    P.real {ω | X n ω = 0} =
      (Measure.pi fun _ : Fin n ↦ ((PMF.uniformOnFintype Bool).toMeasure)).real
        {b : Fin n → Bool | ∑ i, (if b i then (1 : ℤ) else -1) = 0} := by
  let cube : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ ((PMF.uniformOnFintype Bool).toMeasure)
  let signSum : (Fin n → Bool) → ℤ := fun b ↦ ∑ i, (if b i then (1 : ℤ) else -1)
  have hsignSum_meas : Measurable signSum := measurable_of_countable signSum
  have hpreX : {ω | X n ω = 0} = X n ⁻¹' ({0} : Set ℤ) := by
    ext ω
    simp
  have hpreSign : signSum ⁻¹' ({0} : Set ℤ) = {b : Fin n → Bool | signSum b = 0} := by
    ext b
    simp
  have hLaw :=
    hasLaw_position_boolSum
      (P := P) (X := X) (hX_zero := hX_zero) (hX_indep := hX_indep) (hX_law := hX_law) n
  calc
    P.real {ω | X n ω = 0} = (P (X n ⁻¹' ({0} : Set ℤ))).toReal := by
      -- Proof comment: rewrite the return event as the preimage of the singleton `{0}`.
      simp [Measure.real, hpreX]
    _ = ((P.map (X n)) ({0} : Set ℤ)).toReal := by
          rw [Measure.map_apply_of_aemeasurable hLaw.aemeasurable (measurableSet_singleton (0 : ℤ))]
    _ = ((Measure.map signSum cube) ({0} : Set ℤ)).toReal := by
          exact congrArg ENNReal.toReal (congrArg (fun ν : Measure ℤ ↦ ν ({0} : Set ℤ)) hLaw.map_eq)
    _ = (cube (signSum ⁻¹' ({0} : Set ℤ))).toReal := by
          rw [Measure.map_apply hsignSum_meas (measurableSet_singleton (0 : ℤ))]
    _ = cube.real {b : Fin n → Bool | signSum b = 0} := by
          -- Proof comment: evaluate the pushed-forward Boolean-cube law on the singleton `{0}`.
          simp [Measure.real, hpreSign]
    _ = (Measure.pi fun _ : Fin n ↦ ((PMF.uniformOnFintype Bool).toMeasure)).real
          {b : Fin n → Bool | ∑ i, (if b i then (1 : ℤ) else -1) = 0} := by
          rfl

/-- The expectation of `|X_n|` is the sum of the return probabilities
up to time `n - 1`. -/
theorem integral_abs_eq_sum_returns
    (hX_zero : X 0 = 0)
    (hX_indep : iIndepFun (fun n ω ↦ X (n + 1) ω - X n ω) P)
    (hX_law : ∀ n, HasLaw (fun ω ↦ X (n + 1) ω - X n ω) rademacherMeasure P)
    (n : ℕ) :
    ∫ ω, |(X n ω : ℝ)| ∂P = ∑ i ∈ Finset.range n, P.real {ω | X i ω = 0} := by
  induction n with
  | zero =>
      -- Proof comment: the walk starts at `0`, so both sides vanish at time `0`.
      simp [hX_zero]
  | succ n ih =>
      -- Proof comment: use the Bool-cube one-step recursion, then transport the zero-mass term
      -- back to the walk.
      calc
        ∫ ω, |(X (n + 1) ω : ℝ)| ∂P
            =
              ∫ b : Fin (n + 1) → Bool, |((∑ i, (if b i then (1 : ℤ) else -1) : ℤ) : ℝ)|
                ∂(Measure.pi fun _ : Fin (n + 1) ↦ ((PMF.uniformOnFintype Bool).toMeasure)) := by
                  exact integral_abs_eq_boolSum
                    (P := P) (X := X) (hX_zero := hX_zero) (hX_indep := hX_indep)
                    (hX_law := hX_law) (n + 1)
        _ =
              ∫ b : Fin n → Bool, |((∑ i, (if b i then (1 : ℤ) else -1) : ℤ) : ℝ)|
                ∂(Measure.pi fun _ : Fin n ↦ ((PMF.uniformOnFintype Bool).toMeasure)) +
              (Measure.pi fun _ : Fin n ↦ ((PMF.uniformOnFintype Bool).toMeasure)).real
                {b : Fin n → Bool | ∑ i, (if b i then (1 : ℤ) else -1) = 0} := by
                  exact integral_abs_boolSignSum_succ n
        _ = ∫ ω, |(X n ω : ℝ)| ∂P + P.real {ω | X n ω = 0} := by
              rw [← integral_abs_eq_boolSum
                (P := P) (X := X) (hX_zero := hX_zero) (hX_indep := hX_indep)
                (hX_law := hX_law) n,
                ← returnProbability_eq_boolSum_zero
                (P := P) (X := X) (hX_zero := hX_zero) (hX_indep := hX_indep)
                (hX_law := hX_law) n]
        _ = ∑ i ∈ Finset.range (n + 1), P.real {ω | X i ω = 0} := by
              rw [ih, Finset.sum_range_succ]

/-- The even-index return-probability term rewrites to the central
binomial denominator `4^j`. -/
private theorem evenChooseHalf_term_as_centralBinomial (j : ℕ) :
    (Nat.choose (2 * j) j : ℝ) / (2 : ℝ) ^ (2 * j) =
      (Nat.choose (2 * j) j : ℝ) / (4 : ℝ) ^ j := by
  -- Proof comment: rewrite `2^(2*j)` as `(2^2)^j = 4^j`.
  rw [pow_mul]
  norm_num

/-- Summing the even-time central-binomial terms up to time `n - 1`
produces the textbook partial sum. -/
private theorem sum_evenChooseHalf_eq_centralBinomialPartial (n : ℕ) :
    (∑ i ∈ Finset.range n,
      if Even i then (Nat.choose i (i / 2) : ℝ) / (2 : ℝ) ^ i else 0) =
      ∑ j ∈ Finset.range ((n + 1) / 2), (Nat.choose (2 * j) j : ℝ) / (4 : ℝ) ^ j := by
  induction n with
  | zero =>
      -- Proof comment: both sums are empty at time `0`.
      simp
  | succ n ih =>
      -- Proof comment: split off the new index `n` and distinguish whether it is even or odd.
      rw [Finset.sum_range_succ]
      rcases Nat.even_or_odd n with hEven | hOdd
      · rcases hEven with ⟨j, rfl⟩
        have hHalfPrev : ((j + j + 1) / 2) = j := by
          omega
        have hHalfNext : ((j + j + 1 + 1) / 2) = j + 1 := by
          omega
        have hEvenSelf : Even (j + j) := by
          exact ⟨j, rfl⟩
        have hEvenTerm :
            (if Even (j + j) then
              (Nat.choose (j + j) ((j + j) / 2) : ℝ) / (2 : ℝ) ^ (j + j) else 0) =
              (Nat.choose (2 * j) j : ℝ) / (4 : ℝ) ^ j := by
          have hHalf : (j + j) / 2 = j := by
            omega
          rw [ite_eq_left hEvenSelf, hHalf]
          simpa [two_mul] using evenChooseHalf_term_as_centralBinomial j
        rw [hHalfPrev] at ih
        rw [hEvenTerm, ih, hHalfNext, Finset.sum_range_succ]
      · rcases hOdd with ⟨j, rfl⟩
        have hHalfPrev : ((2 * j + 1 + 1) / 2) = j + 1 := by
          omega
        have hHalfNext : ((2 * j + 1 + 1 + 1) / 2) = j + 1 := by
          omega
        have hNotEven : ¬ Even (2 * j + 1) := by
          simp
        rw [hHalfPrev] at ih
        rw [ite_eq_right hNotEven, add_zero, hHalfNext]
        exact ih

/-- For a symmetric simple random walk, the expectation of the absolute position equals the
expected local time at `0`. -/
theorem integral_abs_eq_integral_localTimeAtZero
    (hX_zero : X 0 = 0)
    (hX_indep : iIndepFun (fun n ω ↦ X (n + 1) ω - X n ω) P)
    (hX_law : ∀ n, HasLaw (fun ω ↦ X (n + 1) ω - X n ω) rademacherMeasure P)
    (n : ℕ) : ∫ ω, |(X n ω : ℝ)| ∂P = ∫ ω, localTimeAtZero X n ω ∂P := by
  -- Route correction: we close the expectation identity by comparing the walk recursion from the
  -- Boolean cube with the already-proved local-time recursion.
  calc
    ∫ ω, |(X n ω : ℝ)| ∂P = ∑ i ∈ Finset.range n, P.real {ω | X i ω = 0} := by
      exact integral_abs_eq_sum_returns
        (P := P) (X := X) (hX_zero := hX_zero) (hX_indep := hX_indep) (hX_law := hX_law) n
    _ = ∫ ω, localTimeAtZero X n ω ∂P := by
          symm
          exact integral_localTimeAtZero_eq_sum_returns
            (P := P) (X := X) (hX_zero := hX_zero) (hX_law := hX_law) n

-- Proof sketch: first identify the expectation of `|X_n|` with the expected local time at `0`.
-- Expand the local time as the finite sum of the indicators of the return events `{X_i = 0}`,
-- rewrite the integral of each indicator as `P (X_i = 0)`, use the standard symmetric random-walk
-- return probabilities `P[X_{2j} = 0] = (Nat.choose (2 * j) j : ℝ) / 4^j` and
-- `P[X_{2j+1} = 0] = 0`, and collect the even indices.
/-- For a zero-start walk with independent Rademacher increments, the expected absolute
position at time `n` equals the sum of the central-binomial return probabilities
`∑_{j=0}^{⌊(n-1)/2⌋} binom(2j,j) 4^{-j}`. -/
theorem integral_abs_eq_centralBinomialSum
    (hX_zero : X 0 = 0)
    (hX_indep : iIndepFun (fun n ω ↦ X (n + 1) ω - X n ω) P)
    (hX_law : ∀ n, HasLaw (fun ω ↦ X (n + 1) ω - X n ω) rademacherMeasure P)
    (n : ℕ) :
    ∫ ω, |(X n ω : ℝ)| ∂P =
      ∑ j ∈ Finset.range ((n + 1) / 2), (Nat.choose (2 * j) j : ℝ) / (4 : ℝ) ^ j := by
  -- Route correction: after the expectation/local-time identity is stable, the remaining work is
  -- a Boolean-cube counting computation for the zero-sum event.
  calc
    ∫ ω, |(X n ω : ℝ)| ∂P = ∑ i ∈ Finset.range n, P.real {ω | X i ω = 0} := by
      exact integral_abs_eq_sum_returns
        (P := P) (X := X) (hX_zero := hX_zero) (hX_indep := hX_indep) (hX_law := hX_law) n
    _ = ∑ i ∈ Finset.range n,
          if Even i then (Nat.choose i (i / 2) : ℝ) / (2 : ℝ) ^ i else 0 := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [returnProbability_eq_boolSum_zero
              (P := P) (X := X) (hX_zero := hX_zero) (hX_indep := hX_indep)
              (hX_law := hX_law) i,
              uniformBoolSignSum_zeroMass]
    _ = ∑ j ∈ Finset.range ((n + 1) / 2), (Nat.choose (2 * j) j : ℝ) / (4 : ℝ) ^ j := by
          exact sum_evenChooseHalf_eq_centralBinomialPartial n

end ProbabilityTheory.SimpleRandomWalk

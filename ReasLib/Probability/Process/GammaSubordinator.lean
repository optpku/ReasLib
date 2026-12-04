/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ReasLib.Probability.Distributions.Dirichlet
import ReasLib.Probability.Distributions.GammaSum
import Mathlib.Tactic.FunProp

/-!
# Dirichlet laws from gamma process increments

On a nonempty grid with interval lengths `θ i`, suppose a process starts at zero
and has independent unit-rate Gamma increments with shapes `θ i`. Dividing the
increments by the terminal value gives a vector with Dirichlet law of parameter
`θ`. The terminal value has unit-rate Gamma law of shape `∑ i, θ i` and is
independent of the normalized vector.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 24.
-/

public section

open MeasureTheory
open scoped BigOperators

noncomputable section

universe u

namespace ProbabilityTheory

variable {Ω : Type u}

section Grid

variable {n : ℕ}

/-- The terminal time `t_n = ∑_{j=1}^n θ_j` attached to the parameter vector `θ`. -/
@[expose] def dirichletTerminalTime (θ : Fin n → NNReal) : NNReal :=
  ∑ i, θ i

/-- The cumulative times `t_i = ∑_{j=1}^i θ_j`, with `t_0 = 0`, attached to the parameter vector
`θ`. -/
@[expose] def dirichletCumulativeTimes (θ : Fin n → NNReal) : Fin (n + 1) → NNReal :=
  fun i ↦
    ∑ j : Fin i.1,
      θ (Fin.castLT j (Nat.lt_of_lt_of_le j.2 (Nat.lt_succ_iff.mp i.2)))

/-- The increment `M_{t_i} - M_{t_{i-1}}` along the cumulative times determined by `θ`. -/
@[expose] def gammaCumulativeIncrement
    (θ : Fin n → NNReal) (M : NNReal → Ω → ℝ) (i : Fin n) : Ω → ℝ :=
  fun ω ↦
    M (dirichletCumulativeTimes θ i.succ) ω -
      M (dirichletCumulativeTimes θ i.castSucc) ω

/-- The normalized increment vector
`((M_{t_i} - M_{t_{i-1}}) / M_{t_n})_{i=1}^n`. -/
@[expose] def dirichletNormalizedIncrementVector
    (θ : Fin n → NNReal) (M : NNReal → Ω → ℝ) : Ω → Fin n → ℝ :=
  fun ω i ↦ gammaCumulativeIncrement θ M i ω / M (dirichletTerminalTime θ) ω

/-- The pair consisting of the normalized increment vector and the terminal value `M_{t_n}`. -/
@[expose] def dirichletNormalizedIncrementPair
    (θ : Fin n → NNReal) (M : NNReal → Ω → ℝ) : Ω → (Fin n → ℝ) × ℝ :=
  fun ω ↦ (dirichletNormalizedIncrementVector θ M ω, M (dirichletTerminalTime θ) ω)

/-- The normalized increment pair has the normalized vector as its first coordinate and
the process value at the terminal time as its second coordinate. -/
theorem dirichletNormalizedIncrementPair_def
    (θ : Fin n → NNReal) (M : NNReal → Ω → ℝ) :
    dirichletNormalizedIncrementPair θ M =
      fun ω ↦
        (dirichletNormalizedIncrementVector θ M ω, M (dirichletTerminalTime θ) ω) := by
  rfl

end Grid

variable [MeasurableSpace Ω] {n : ℕ} {P : ProbabilityMeasure Ω}

/-- The unit-rate Gamma measure with zero shape is the zero measure. -/
private theorem gammaMeasure_zero_shape_eq_zero :
    ProbabilityTheory.gammaMeasure (0 : ℝ) 1 = 0 := by
  -- Proof comment: after `Gamma 0 = 0`, the density vanishes pointwise on every measurable set.
  ext s hs
  simp [ProbabilityTheory.gammaMeasure, ProbabilityTheory.gammaPDF, ProbabilityTheory.gammaPDFReal,
    Real.Gamma_zero, hs]

/-- A unit-rate Gamma law of nonnegative shape coming from a probability source has strictly
positive shape. -/
private theorem gammaShapePos_of_hasLawUnitRate
    {X : Ω → ℝ} {a : NNReal}
    (hX : HasLaw X (ProbabilityTheory.gammaMeasure (a : ℝ) 1) (P : Measure Ω)) :
    0 < (a : ℝ) := by
  -- Proof comment: `HasLaw` transfers the probability-measure property to the target Gamma law,
  -- ruling out the degenerate zero-shape case.
  by_cases hzero : a = 0
  · have hprob : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (a : ℝ) 1) :=
      hX.isProbabilityMeasure_iff.mp inferInstance
    have huniv : (ProbabilityTheory.gammaMeasure (a : ℝ) 1) Set.univ = 1 := hprob.measure_univ
    rw [hzero] at huniv
    have : False := by
      simp [gammaMeasure_zero_shape_eq_zero] at huniv
    exact False.elim this
  · exact_mod_cast (show 0 < a from pos_iff_ne_zero.mpr hzero)

/-- Finite telescoping over successive `Fin` indices leaves only the
last value minus the first value. -/
private theorem sum_succ_sub_castSucc_eq_last_sub_zero {α : Type*} [AddCommGroup α]
    {m : ℕ} (f : Fin (m + 1) → α) :
    (∑ i : Fin m, (f i.succ - f i.castSucc)) = f (Fin.last m) - f 0 := by
  induction m with
  | zero =>
      -- Proof comment: the empty sum telescopes trivially.
      simp
  | succ m ih =>
      -- Proof comment: split off the final edge, rewrite the head block as the same telescope for
      -- the prefix function `i ↦ f i.castSucc`, and then cancel the middle terms.
      rw [Fin.sum_univ_castSucc]
      have hhead :
          (∑ x : Fin m, (f x.castSucc.succ - f x.castSucc.castSucc)) =
            (∑ x : Fin m,
              (((fun i : Fin (m + 1) ↦ f i.castSucc) x.succ) -
                ((fun i : Fin (m + 1) ↦ f i.castSucc) x.castSucc))) := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        rfl
      rw [hhead, ih (fun i : Fin (m + 1) ↦ f i.castSucc)]
      simp

/-- On the grid with successive lengths `θ i`, the process `M` starts at zero and has
independent increments under `P`, with a unit-rate Gamma law of shape `θ i` on each interval. -/
structure IsGammaSubordinatorAtDirichletTimes
    (P : ProbabilityMeasure Ω) (θ : Fin n → NNReal) (M : NNReal → Ω → ℝ) : Prop where
  /-- The gamma subordinator starts from `0`. -/
  map_zero : ∀ ω, M 0 ω = 0
  /-- The cumulative increments `M_{t_i} - M_{t_{i-1}}` are independent. -/
  indep_increments :
    iIndepFun (fun i ↦ gammaCumulativeIncrement θ M i) (P : Measure Ω)
  /-- Each cumulative increment has the Gamma law with shape parameter `θ i` and unit rate. -/
  increment_hasLaw : ∀ i,
    HasLaw (gammaCumulativeIncrement θ M i)
      (ProbabilityTheory.gammaMeasure (θ i : ℝ) 1) (P : Measure Ω)

/-- A process starting at zero whose cumulative increment vector has the product of unit-rate
Gamma laws with positive shapes `θ i` has independent increments with those coordinate laws
at the cumulative times determined by `θ`. -/
def IsGammaSubordinatorAtDirichletTimes.ofProductLaw
    {P : ProbabilityMeasure Ω} {θ : Fin n → NNReal} {M : NNReal → Ω → ℝ}
    (hZero : ∀ ω, M 0 ω = 0) (hθ : ∀ i, 0 < (θ i : ℝ))
    (hJoint : HasLaw (fun ω i ↦ gammaCumulativeIncrement θ M i ω)
      (Measure.pi fun i ↦ gammaMeasure (θ i : ℝ) 1) (P : Measure Ω)) :
    IsGammaSubordinatorAtDirichletTimes P θ M := by
  have : ∀ i : Fin n, IsProbabilityMeasure (gammaMeasure (θ i : ℝ) 1) :=
    fun i ↦ isProbabilityMeasure_gammaMeasure (hθ i) zero_lt_one
  have hMarginal : ∀ i, HasLaw (gammaCumulativeIncrement θ M i)
      (gammaMeasure (θ i : ℝ) 1) (P : Measure Ω) := fun i ↦
    (measurePreserving_eval (fun j ↦ gammaMeasure (θ j : ℝ) 1) i).hasLaw.comp hJoint
  exact ⟨hZero, (iIndepFun_iff_hasLaw_pi_pi hMarginal).2 hJoint, hMarginal⟩

/-- The cumulative increments of a process satisfying the finite-grid Gamma subordinator
predicate have joint law equal to the product of their unit-rate Gamma laws. -/
theorem IsGammaSubordinatorAtDirichletTimes.hasLaw_increments
    {θ : Fin n → NNReal} {M : NNReal → Ω → ℝ}
    (hGamma : IsGammaSubordinatorAtDirichletTimes P θ M) :
    HasLaw (fun ω i ↦ gammaCumulativeIncrement θ M i ω)
      (Measure.pi fun i ↦ gammaMeasure (θ i : ℝ) 1) (P : Measure Ω) :=
  hGamma.indep_increments.hasLaw_pi hGamma.increment_hasLaw

variable (θ : Fin n → NNReal) (M : NNReal → Ω → ℝ)

omit [MeasurableSpace Ω] in
/-- If `M` starts at zero, its cumulative increments sum pointwise to the value at the
terminal grid time. -/
theorem sum_gammaCumulativeIncrement_eq_terminalValue
    (hZero : ∀ ω, M 0 ω = 0) (ω : Ω) :
    ∑ i, gammaCumulativeIncrement θ M i ω = M (dirichletTerminalTime θ) ω := by
  -- Proof comment: first telescope the successive differences of the cumulative-time values.
  calc
    ∑ i, gammaCumulativeIncrement θ M i ω
        = M (dirichletCumulativeTimes θ (Fin.last n)) ω -
            M (dirichletCumulativeTimes θ 0) ω := by
              simpa [gammaCumulativeIncrement] using
                (sum_succ_sub_castSucc_eq_last_sub_zero
                  (f := fun i : Fin (n + 1) ↦ M (dirichletCumulativeTimes θ i) ω))
    _ = M (dirichletTerminalTime θ) ω - M 0 ω := by
          -- Proof comment: the cumulative-time grid starts at `0` and ends at `t_n`.
          have hlastTime : dirichletCumulativeTimes θ (Fin.last n) = dirichletTerminalTime θ := by
            rw [dirichletCumulativeTimes, dirichletTerminalTime]
            simp only [Fin.val_last]
            refine Finset.sum_congr rfl ?_
            intro i hi
            congr
          have hzeroTime : dirichletCumulativeTimes θ 0 = 0 := by
            simp [dirichletCumulativeTimes]
          rw [hlastTime, hzeroTime]
    _ = M (dirichletTerminalTime θ) ω := by
          rw [hZero ω, sub_zero]

/-- For a process starting at zero, dividing the increments by the terminal value is
coordinatewise division of the increment vector by its coordinate sum. -/
private theorem dirichletNormalizedIncrementVector_eq_normalize
    (hGamma : IsGammaSubordinatorAtDirichletTimes P θ M) :
    dirichletNormalizedIncrementVector θ M =
      (fun y : Fin n → ℝ ↦ fun i ↦ y i / ∑ j, y j) ∘
        (fun ω i ↦ gammaCumulativeIncrement θ M i ω) := by
  -- Proof comment: both sides divide the same increment coordinate by the total increment sum,
  -- and the latter is `M t_n` by the telescoping lemma above.
  funext ω i
  simp [Function.comp, dirichletNormalizedIncrementVector,
    sum_gammaCumulativeIncrement_eq_terminalValue θ M hGamma.map_zero ω]

/-- For a process starting at zero, the normalized increment pair is obtained by
mapping the increment vector to its normalization and coordinate sum. -/
private theorem dirichletNormalizedIncrementPair_eq_normalizeWithSum_incrementVector
    (hGamma : IsGammaSubordinatorAtDirichletTimes P θ M) :
    dirichletNormalizedIncrementPair θ M =
      (fun y : Fin n → ℝ ↦ ((fun i ↦ y i / ∑ j, y j), ∑ j, y j)) ∘
        (fun ω i ↦ gammaCumulativeIncrement θ M i ω) := by
  -- Proof comment: rewrite the first coordinate by normalization and the second by the telescoping
  -- identity for the cumulative increment sum.
  funext ω
  ext i <;> simp [Function.comp, dirichletNormalizedIncrementPair,
    dirichletNormalizedIncrementVector,
    sum_gammaCumulativeIncrement_eq_terminalValue θ M hGamma.map_zero ω]

/-- On a nonempty grid with successive lengths `θ i`, suppose `M` starts at zero and
has independent unit-rate Gamma increments of shapes `θ i`. The normalized increments
and the terminal value have joint law given by the ambient Dirichlet measure of shapes
`θ i` times the unit-rate Gamma law of shape `∑ i, θ i`. -/
theorem hasLaw_gammaSubordinator_normalizedPair
    (hn : 0 < n)
    (hGamma : IsGammaSubordinatorAtDirichletTimes P θ M) :
    let X : Ω → Fin n → ℝ := dirichletNormalizedIncrementVector θ M
    let S : Ω → ℝ := fun ω ↦ M (dirichletTerminalTime θ) ω
    HasLaw (fun ω ↦ (X ω, S ω))
      ((dirichletVectorMeasure fun i ↦ (θ i : ℝ)).prod
        (ProbabilityTheory.gammaMeasure (dirichletTerminalTime θ : ℝ) 1))
      (P : Measure Ω) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨m, rfl⟩
  have hθ (i : Fin (m + 1)) : 0 < (θ i : ℝ) :=
    gammaShapePos_of_hasLawUnitRate (hGamma.increment_hasLaw i)
  have hTransport :
      HasLaw
        (fun y : Fin (m + 1) → ℝ ↦ ((fun i ↦ y i / ∑ j, y j), ∑ j, y j))
        ((dirichletVectorMeasure fun i ↦ (θ i : ℝ)).prod
          (gammaMeasure (dirichletTerminalTime θ : ℝ) 1))
        (Measure.pi fun i : Fin (m + 1) ↦ gammaMeasure (θ i : ℝ) 1) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [dirichletTerminalTime, NNReal.coe_sum] using
      map_dirichletVector_normalize_sum (fun i ↦ (θ i : ℝ)) hθ
  change HasLaw (dirichletNormalizedIncrementPair θ M) _ _
  rw [dirichletNormalizedIncrementPair_eq_normalizeWithSum_incrementVector θ M hGamma]
  exact hTransport.comp hGamma.hasLaw_increments

/-- On a nonempty grid with successive lengths `θ i`, the increments of a zero-start
process with independent unit-rate Gamma increments of shapes `θ i`, divided by its
terminal value, have ambient Dirichlet law of shapes `θ i`. -/
theorem hasLaw_gammaSubordinator_normalizedIncrements
    (_hn : 0 < n)
    (hGamma : IsGammaSubordinatorAtDirichletTimes P θ M) :
    let X : Ω → Fin n → ℝ := dirichletNormalizedIncrementVector θ M
    HasLaw X (dirichletVectorMeasure fun i ↦ (θ i : ℝ)) (P : Measure Ω) := by
  have hNormalize :
      HasLaw (fun y : Fin n → ℝ ↦ fun i ↦ y i / ∑ j, y j)
        (dirichletVectorMeasure fun i ↦ (θ i : ℝ))
        (Measure.pi fun i : Fin n ↦ gammaMeasure (θ i : ℝ) 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [dirichletVectorMeasure_def]
  change HasLaw (dirichletNormalizedIncrementVector θ M) _ _
  rw [dirichletNormalizedIncrementVector_eq_normalize θ M hGamma]
  exact hNormalize.comp hGamma.hasLaw_increments

/-- On a nonempty grid with successive lengths `θ i`, a zero-start process with
independent unit-rate Gamma increments of shapes `θ i` has a unit-rate Gamma terminal
law of shape `∑ i, θ i`. -/
theorem hasLaw_gammaSubordinator_terminalValue
    (hn : 0 < n)
    (hGamma : IsGammaSubordinatorAtDirichletTimes P θ M) :
    let S : Ω → ℝ := fun ω ↦ M (dirichletTerminalTime θ) ω
    HasLaw S
      (ProbabilityTheory.gammaMeasure (dirichletTerminalTime θ : ℝ) 1)
      (P : Measure Ω) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨m, rfl⟩
  have hθ (i : Fin (m + 1)) : 0 < (θ i : ℝ) :=
    gammaShapePos_of_hasLawUnitRate (hGamma.increment_hasLaw i)
  have hS : (fun ω ↦ M (dirichletTerminalTime θ) ω) =
      (fun y : Fin (m + 1) → ℝ ↦ ∑ i, y i) ∘
        (fun ω i ↦ gammaCumulativeIncrement θ M i ω) := by
    funext ω
    exact (sum_gammaCumulativeIncrement_eq_terminalValue θ M hGamma.map_zero ω).symm
  change HasLaw (fun ω ↦ M (dirichletTerminalTime θ) ω) _ _
  rw [hS]
  simpa only [dirichletTerminalTime, NNReal.coe_sum] using
    (ProbabilityTheory.hasLaw_sum_piGamma (fun i ↦ (θ i : ℝ)) hθ).comp
      hGamma.hasLaw_increments

/-- On a nonempty grid with successive lengths `θ i`, the increments of a zero-start
process with independent unit-rate Gamma increments of shapes `θ i`, divided by its
terminal value, are independent of that terminal value. -/
theorem indepFun_gammaSubordinator_normalizedIncrements_terminalValue
    (hn : 0 < n)
    (hGamma : IsGammaSubordinatorAtDirichletTimes P θ M) :
    let X : Ω → Fin n → ℝ := dirichletNormalizedIncrementVector θ M
    let S : Ω → ℝ := fun ω ↦ M (dirichletTerminalTime θ) ω
    IndepFun X S (P : Measure Ω) := by
  exact (indepFun_iff_hasLaw_prodMk_prod
    (hasLaw_gammaSubordinator_normalizedIncrements θ M hn hGamma)
    (hasLaw_gammaSubordinator_terminalValue θ M hn hGamma)).2
    (hasLaw_gammaSubordinator_normalizedPair θ M hn hGamma)

end ProbabilityTheory

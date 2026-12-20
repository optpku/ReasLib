/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Markov.Absorption
public import ReasLib.Probability.Process.Markov.Coalescent
public import ReasLib.Probability.Process.Markov.PathLaw
public import ReasLib.Probability.RandomWalk.LatticeDifference
import Mathlib.Tactic.FunProp

/-!
# Coalescent couplings of lattice walks

Two copies evolve independently until they meet and then move together.
Subtracting their positions gives the difference walk, absorbed at zero.
The same projection identifies disagreement probabilities with probabilities
that the absorbed difference is still nonzero.

For a translation-invariant, irreducible, aperiodic recurrent lattice walk,
the probability of disagreement at or after time `n` tends to zero from
every starting pair.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 18.
-/

public section

open Filter MeasureTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

universe u v

variable {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The coalescent disagreement event at time `n` is the event that
the difference process is nonzero. -/
theorem coalescentDisagreementEvent_eq_differenceEvent {d : ℕ}
    (Z : ℕ → Ω' → LatticePoint d × LatticePoint d) (n : ℕ) :
    {ω | (Z n ω).1 ≠ (Z n ω).2} =
      {ω | (Z n ω).1 - (Z n ω).2 ≠ 0} := by
  -- Proof comment: rewrite disagreement of the two coordinates as nonvanishing of their
  -- difference and then simplify pointwise.
  ext ω
  change (Z n ω).1 ≠ (Z n ω).2 ↔ (Z n ω).1 - (Z n ω).2 ≠ 0
  exact sub_ne_zero.symm

/-- The tail disagreement event from time `n` onward is exactly the
corresponding tail event for the difference process. -/
theorem coalescentTailDisagreementEvent_eq_differenceTailEvent {d : ℕ}
    (Z : ℕ → Ω' → LatticePoint d × LatticePoint d) (n : ℕ) :
    (⋃ m ≥ n, {ω | (Z m ω).1 ≠ (Z m ω).2}) =
      ⋃ m ≥ n, {ω | (Z m ω).1 - (Z m ω).2 ≠ 0} := by
  -- Proof comment: rewrite each time-slice event through
  -- `coalescentDisagreementEvent_eq_differenceEvent` and then simplify the indexed union.
  ext ω
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨m, hm, hω⟩
    exact ⟨m, hm, by
      exact sub_ne_zero.symm.mp hω⟩
  · rintro ⟨m, hm, hω⟩
    exact ⟨m, hm, by
      exact sub_ne_zero.symm.mpr hω⟩

/-- The disagreement tail probabilities can be rewritten as the
corresponding tail probabilities of the difference process. -/
theorem coalescentTailDisagreementProb_eq_differenceTailProb {d : ℕ}
    (Pcouple : LatticePoint d × LatticePoint d → ProbabilityMeasure Ω')
    (Z : ℕ → Ω' → LatticePoint d × LatticePoint d)
    (x y : LatticePoint d) (n : ℕ) :
    (Pcouple (x, y) : Measure Ω') (⋃ m ≥ n, {ω | (Z m ω).1 ≠ (Z m ω).2}) =
      (Pcouple (x, y) : Measure Ω') (⋃ m ≥ n, {ω | (Z m ω).1 - (Z m ω).2 ≠ 0}) := by
  -- Proof comment: once the underlying sets agree, the corresponding tail probabilities agree as
  -- well.
  rw [coalescentTailDisagreementEvent_eq_differenceTailEvent (Z := Z) n]

/-- An off-diagonal coalescent row is the product of the two
independent one-step rows. -/
lemma coalescentRow_eq_prod_of_ne
    {d : ℕ} (p : LatticePoint d → LatticePoint d → ENNReal)
    {x y : LatticePoint d} (hxy : x ≠ y) :
    discreteMatrixKernel (independentCoalescentMatrix p) (x, y) =
      (discreteMatrixKernel p x).prod (discreteMatrixKernel p y) := by
  refine Measure.ext_of_singleton ?_
  intro b
  rcases b with ⟨z, w⟩
  have hsingleton :
      ({((z, w) : LatticePoint d × LatticePoint d)} :
          Set (LatticePoint d × LatticePoint d)) =
        ({z} : Set (LatticePoint d)) ×ˢ ({w} : Set (LatticePoint d)) := by
    ext s
    simp
  -- Proof comment: compare both rows on singleton rectangles and then unfold the off-diagonal
  -- branch of `independentCoalescentMatrix`.
  rw [discreteMatrixKernel_apply_singleton, hsingleton]
  rw [Measure.prod_prod]
  rw [discreteMatrixKernel_apply_singleton, discreteMatrixKernel_apply_singleton]
  rw [independentCoalescentMatrix_apply_of_ne (p := p) hxy]

/-- Subtracting the coordinates of the product row yields the free
difference kernel at the current displacement. -/
lemma productPairDifferenceRow_eq_freeDifferenceKernel
    {d : ℕ} (ν : PMF (LatticePoint d))
    {p : LatticePoint d → LatticePoint d → ENNReal}
    (hkernel : discreteMatrixKernel p = Kernel.translate ν.toMeasure)
    (x y : LatticePoint d) :
    Measure.map (fun s : LatticePoint d × LatticePoint d ↦ s.1 - s.2)
      ((discreteMatrixKernel p x).prod (discreteMatrixKernel p y)) =
      discreteMatrixKernel (differenceStepMatrix ν) (x - y) := by
  let μ : Measure (LatticePoint d) := ν.toMeasure
  have hx :
      discreteMatrixKernel p x =
        Measure.map (fun z : LatticePoint d ↦ x + z) μ := by
    -- Proof comment: the row at `x` is the translate of the common increment law.
    rw [hkernel, Kernel.translate_apply, Measure.dirac_conv]
  have hy :
      discreteMatrixKernel p y =
        Measure.map (fun z : LatticePoint d ↦ y + z) μ := by
    -- Proof comment: the same translation formula applies to the row at `y`.
    rw [hkernel, Kernel.translate_apply, Measure.dirac_conv]
  have hcomp₁ :
      (fun s : LatticePoint d × LatticePoint d ↦ s.1 - s.2) ∘
          Prod.map (fun z : LatticePoint d ↦ x + z) (fun z : LatticePoint d ↦ y + z) =
        fun s : LatticePoint d × LatticePoint d ↦ (x - y) + (s.1 - s.2) := by
    funext s
    simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have hcomp₂ :
      (fun s : LatticePoint d × LatticePoint d ↦ (x - y) + (s.1 - s.2)) =
        (fun z : LatticePoint d ↦ (x - y) + z) ∘
          (fun s : LatticePoint d × LatticePoint d ↦ s.1 - s.2) := by
    rfl
  rw [hx, hy]
  -- Proof comment: move the subtraction map through the translated product measure and recognize
  -- the resulting translated difference-step law.
  calc
    Measure.map (fun s : LatticePoint d × LatticePoint d ↦ s.1 - s.2)
        ((Measure.map (fun z : LatticePoint d ↦ x + z) μ).prod
          (Measure.map (fun z : LatticePoint d ↦ y + z) μ)) =
      Measure.map (fun s : LatticePoint d × LatticePoint d ↦ s.1 - s.2)
        ((μ.prod μ).map
          (Prod.map (fun z : LatticePoint d ↦ x + z) (fun z : LatticePoint d ↦ y + z))) := by
            rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    _ =
        Measure.map (fun s : LatticePoint d × LatticePoint d ↦ (x - y) + (s.1 - s.2))
          (μ.prod μ) := by
            rw [Measure.map_map (by fun_prop) (by fun_prop)]
            simp [hcomp₁]
    _ =
        Measure.map (fun z : LatticePoint d ↦ (x - y) + z)
          (Measure.map (fun s : LatticePoint d × LatticePoint d ↦ s.1 - s.2) (μ.prod μ)) := by
            rw [hcomp₂]
            rw [← Measure.map_map (μ := μ.prod μ)
              (f := fun s : LatticePoint d × LatticePoint d ↦ s.1 - s.2)
              (g := fun z : LatticePoint d ↦ (x - y) + z) (by fun_prop) (by fun_prop)]
    _ =
        Measure.map (fun z : LatticePoint d ↦ (x - y) + z)
          (differenceStepPMF ν).toMeasure := by
            simp [differenceStepPMF, Measure.toPMF_toMeasure, μ]
    _ = discreteMatrixKernel (differenceStepMatrix ν) (x - y) := by
          rw [differenceStepMatrix, latticeConvolutionStepMatrixKernel_eq,
            Kernel.translate_apply, Measure.dirac_conv]

/-- One coalescent step from a diagonal state has no off-diagonal
mass. -/
private theorem coalescentDiagonalOffDiagonalMass_eq_zero
    {d : ℕ} {p : LatticePoint d → LatticePoint d → ENNReal}
    (x : LatticePoint d) :
    discreteMatrixKernel (independentCoalescentMatrix p) (x, x)
      {s : LatticePoint d × LatticePoint d | s.1 ≠ s.2} = 0 := by
  let offDiag : Set (LatticePoint d × LatticePoint d) := {s | s.1 ≠ s.2}
  rw [discreteMatrixKernel_apply,
    Measure.sum_apply _ (show MeasurableSet offDiag from MeasurableSet.of_discrete)]
  refine ENNReal.tsum_eq_zero.mpr ?_
  intro s
  rcases s with ⟨z, w⟩
  by_cases hs : z ≠ w
  · -- Proof comment: every off-diagonal singleton already has zero diagonal-row mass.
    simpa [Measure.smul_apply, Measure.dirac_apply', offDiag, hs] using
      independentCoalescentMatrix_apply_diag_of_ne (p := p) (x := x) hs
  · -- Proof comment: diagonal singletons lie outside `offDiag`, so the restricted Dirac mass
    -- vanishes immediately.
    simp [Measure.smul_apply, Measure.dirac_apply', offDiag, hs]

/-- Subtracting a diagonal coalescent row collapses to the absorbing
Dirac row at `0`. -/
private lemma coalescentDiagonalDifferenceRow_eq_absorbZeroRow
    {d : ℕ} {p q : LatticePoint d → LatticePoint d → ENNReal}
    [IsMarkovKernel (discreteMatrixKernel p)]
    (x : LatticePoint d) :
    Measure.map (fun s : LatticePoint d × LatticePoint d ↦ s.1 - s.2)
      (discreteMatrixKernel (independentCoalescentMatrix p) (x, x)) =
      discreteMatrixKernel (Absorption.stepMatrix 0 q) 0 := by
  have hp : IsStochasticMatrix p := by
    intro z
    let hprob : IsProbabilityMeasure (discreteMatrixKernel p z) :=
      (inferInstance : IsMarkovKernel (discreteMatrixKernel p)).isProbabilityMeasure z
    simpa [discreteMatrixKernel_univ] using hprob.measure_univ
  have hstochastic : IsStochasticMatrix (independentCoalescentMatrix p) := by
    exact independentCoalescentMatrix_isStochasticMatrix (p := p) hp
  refine Measure.ext_of_singleton ?_
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
    have hpreimage :
        (fun s : LatticePoint d × LatticePoint d ↦ s.1 - s.2) ⁻¹'
            ({0} : Set (LatticePoint d)) =
          {s : LatticePoint d × LatticePoint d | s.1 = s.2} := by
      ext s
      simp [sub_eq_zero]
    rw [hpreimage]
    let offDiag : Set (LatticePoint d × LatticePoint d) := {s | s.1 ≠ s.2}
    have hOff :
        discreteMatrixKernel (independentCoalescentMatrix p) (x, x) offDiag = 0 := by
      simpa [offDiag] using coalescentDiagonalOffDiagonalMass_eq_zero (p := p) x
    have hDiag :
        discreteMatrixKernel (independentCoalescentMatrix p) (x, x)
          {s : LatticePoint d × LatticePoint d | s.1 = s.2} = 1 := by
      have hcompl_zero :
          discreteMatrixKernel (independentCoalescentMatrix p) (x, x)
            ({s : LatticePoint d × LatticePoint d | s.1 = s.2}ᶜ) = 0 := by
        simpa [offDiag, Set.compl_ofPred, not_not] using hOff
      calc
        discreteMatrixKernel (independentCoalescentMatrix p) (x, x)
            {s : LatticePoint d × LatticePoint d | s.1 = s.2} =
          discreteMatrixKernel (independentCoalescentMatrix p) (x, x) Set.univ := by
              exact
                measure_of_measure_compl_eq_zero
                  (μ := discreteMatrixKernel (independentCoalescentMatrix p) (x, x))
                  hcompl_zero
        _ = 1 := by
              simpa [discreteMatrixKernel_univ] using hstochastic (x, x)
    calc
      discreteMatrixKernel (independentCoalescentMatrix p) (x, x)
          {s : LatticePoint d × LatticePoint d | s.1 = s.2} = 1 := hDiag
      _ = discreteMatrixKernel (Absorption.stepMatrix 0 q) 0
            ({0} : Set (LatticePoint d)) := by
              rw [discreteMatrixKernel_apply_singleton, Absorption.stepMatrix_apply_at, ite_eq_left rfl]
  · have hsubset :
        (fun s : LatticePoint d × LatticePoint d ↦ s.1 - s.2) ⁻¹' ({w} : Set (LatticePoint d)) ⊆
          {s : LatticePoint d × LatticePoint d | s.1 ≠ s.2} := by
      intro s hs
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hs
      have hne : s.1 - s.2 ≠ 0 := by
        rwa [hs]
      exact fun hEq ↦ hne (sub_eq_zero.mpr hEq)
    let offDiag : Set (LatticePoint d × LatticePoint d) := {s | s.1 ≠ s.2}
    have hOff :
        discreteMatrixKernel (independentCoalescentMatrix p) (x, x) offDiag = 0 := by
      simpa [offDiag] using coalescentDiagonalOffDiagonalMass_eq_zero (p := p) x
    have hright :
        discreteMatrixKernel (Absorption.stepMatrix 0 q) 0 ({w} : Set (LatticePoint d)) = 0 := by
      rw [discreteMatrixKernel_apply_singleton, Absorption.stepMatrix_apply_at]
      simp [hw]
    have hleft :
        Measure.map (fun s : LatticePoint d × LatticePoint d ↦ s.1 - s.2)
            (discreteMatrixKernel (independentCoalescentMatrix p) (x, x))
            ({w} : Set (LatticePoint d)) = 0 := by
      refine le_antisymm ?_ bot_le
      calc
        Measure.map (fun s : LatticePoint d × LatticePoint d ↦ s.1 - s.2)
            (discreteMatrixKernel (independentCoalescentMatrix p) (x, x))
            ({w} : Set (LatticePoint d)) =
          discreteMatrixKernel (independentCoalescentMatrix p) (x, x)
            ((fun s : LatticePoint d × LatticePoint d ↦ s.1 - s.2) ⁻¹'
              ({w} : Set (LatticePoint d))) := by
                rw [Measure.map_apply (by fun_prop) (measurableSet_singleton w)]
        _ ≤ discreteMatrixKernel (independentCoalescentMatrix p) (x, x) offDiag := by
              exact measure_mono hsubset
        _ = 0 := hOff
    rw [hleft, hright]

/-- Subtracting the coordinates of one coalescent step gives the
absorbed difference kernel. -/
lemma coalescentDifferenceRow_eq_absorbedDifferenceKernel
    {d : ℕ} (ν : PMF (LatticePoint d))
    {p : LatticePoint d → LatticePoint d → ENNReal}
    [IsMarkovKernel (discreteMatrixKernel p)]
    (hkernel : discreteMatrixKernel p = Kernel.translate ν.toMeasure)
    (x y : LatticePoint d) :
    Measure.map (fun s : LatticePoint d × LatticePoint d ↦ s.1 - s.2)
      (discreteMatrixKernel (independentCoalescentMatrix p) (x, y)) =
      discreteMatrixKernel (Absorption.stepMatrix 0 (differenceStepMatrix ν)) (x - y) := by
  -- The diagonal row becomes a Dirac mass and the off-diagonal row gives a free difference step.
  by_cases hxy : x = y
  · subst hxy
    simpa [sub_self] using
      coalescentDiagonalDifferenceRow_eq_absorbZeroRow
        (p := p) (q := differenceStepMatrix ν) x
  · -- Proof comment: off the diagonal, subtracting the coordinates of the coalescent row recovers
    -- the free difference row, and absorption leaves that row unchanged away from `0`.
    rw [coalescentRow_eq_prod_of_ne (p := p) hxy]
    rw [productPairDifferenceRow_eq_freeDifferenceKernel (ν := ν) hkernel x y]
    have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hrow :
        discreteMatrixKernel (Absorption.stepMatrix 0 (differenceStepMatrix ν)) (x - y) =
          discreteMatrixKernel (differenceStepMatrix ν) (x - y) := by
      refine Measure.ext_of_singleton ?_
      intro w
      rw [discreteMatrixKernel_apply_singleton, discreteMatrixKernel_apply_singleton]
      rw [Absorption.stepMatrix_apply_of_ne 0 (differenceStepMatrix ν) hdiff]
    exact hrow.symm

/-- Pushing the coalescent `n`-step law through subtraction yields
the absorbed difference `n`-step law. -/
lemma coalescentDifferencePow_map_eq_absorbedDifferencePow
    {d : ℕ} (ν : PMF (LatticePoint d))
    {p : LatticePoint d → LatticePoint d → ENNReal}
    [IsMarkovKernel (discreteMatrixKernel p)]
    [IsMarkovKernel (discreteMatrixKernel (Absorption.stepMatrix 0 (differenceStepMatrix ν)))]
    (hkernel : discreteMatrixKernel p = Kernel.translate ν.toMeasure) :
    ∀ n : ℕ, ∀ x y : LatticePoint d,
      Measure.map (fun s : LatticePoint d × LatticePoint d ↦ s.1 - s.2)
        ((discreteMatrixKernel (independentCoalescentMatrix p) ^ n) (x, y)) =
        (discreteMatrixKernel (Absorption.stepMatrix 0 (differenceStepMatrix ν)) ^ n) (x - y) := by
  let κPair : Kernel (LatticePoint d × LatticePoint d) (LatticePoint d × LatticePoint d) :=
    discreteMatrixKernel (independentCoalescentMatrix p)
  let κAbs : Kernel (LatticePoint d) (LatticePoint d) :=
    discreteMatrixKernel (Absorption.stepMatrix 0 (differenceStepMatrix ν))
  let diff : LatticePoint d × LatticePoint d → LatticePoint d := fun s ↦ s.1 - s.2
  -- Use the Chapman–Kolmogorov equation on singleton masses.
  have hdiff_meas : Measurable diff := Measurable.of_discrete
  intro n
  induction n with
  | zero =>
      intro x y
      -- Proof comment: at time `0`, both sides are the Dirac mass at the initial difference.
      refine Measure.ext_of_singleton ?_
      intro w
      rw [Measure.map_apply (by fun_prop) (measurableSet_singleton w)]
      simp only [pow_zero]
      change Measure.dirac (x, y) (diff ⁻¹' ({w} : Set (LatticePoint d))) =
        Measure.dirac (x - y) ({w} : Set (LatticePoint d))
      by_cases h : x - y = w
      · simp [Measure.dirac_apply', diff, h]
      · simp [Measure.dirac_apply', diff, h]
  | succ n ih =>
      intro x y
      -- Proof comment: rewrite the successor step through the pushed-forward `n`-step law, then
      -- replace the one-step coalescent row by the absorbed difference row.
      refine Measure.ext_of_singleton ?_
      intro w
      have hpreimage_meas :
          MeasurableSet (diff ⁻¹' ({w} : Set (LatticePoint d))) :=
        hdiff_meas (measurableSet_singleton w)
      calc
        Measure.map diff ((κPair ^ (n + 1)) (x, y)) ({w} : Set (LatticePoint d)) =
            ((κPair ^ (n + 1)) (x, y)) (diff ⁻¹' ({w} : Set (LatticePoint d))) := by
              rw [Measure.map_apply hdiff_meas (measurableSet_singleton w)]
        _ =
            ∫⁻ s : LatticePoint d × LatticePoint d,
              (κPair s) (diff ⁻¹' ({w} : Set (LatticePoint d))) ∂((κPair ^ n) (x, y)) := by
                rw [Kernel.pow_succ_apply_eq_lintegral κPair n (x, y) hpreimage_meas]
        _ =
            ∫⁻ s : LatticePoint d × LatticePoint d,
              Measure.map diff (κPair s) ({w} : Set (LatticePoint d)) ∂((κPair ^ n) (x, y)) := by
                refine lintegral_congr_ae <| Filter.Eventually.of_forall ?_
                intro s
                symm
                exact Measure.map_apply hdiff_meas (measurableSet_singleton w)
        _ =
            ∫⁻ s : LatticePoint d × LatticePoint d,
              κAbs (diff s) ({w} : Set (LatticePoint d)) ∂((κPair ^ n) (x, y)) := by
                refine lintegral_congr_ae <| Filter.Eventually.of_forall ?_
                intro s
                rcases s with ⟨a, b⟩
                have hrow : Measure.map diff (κPair (a, b)) = κAbs (a - b) := by
                  simpa [κPair, κAbs, diff] using
                    (coalescentDifferenceRow_eq_absorbedDifferenceKernel
                      (ν := ν) (p := p) hkernel a b)
                exact congrArg
                  (fun μ : Measure (LatticePoint d) ↦ μ ({w} : Set (LatticePoint d))) hrow
        _ =
            ∫⁻ z : LatticePoint d,
              κAbs z ({w} : Set (LatticePoint d))
                ∂Measure.map diff ((κPair ^ n) (x, y)) := by
                symm
                exact
                  MeasureTheory.lintegral_map'
                    (μ := ((κPair ^ n) (x, y)))
                    (f := fun z : LatticePoint d ↦ κAbs z ({w} : Set (LatticePoint d)))
                    (g := diff)
                    (Kernel.measurable_coe κAbs (measurableSet_singleton w)).aemeasurable
                    hdiff_meas.aemeasurable
        _ =
            ∫⁻ z : LatticePoint d,
              κAbs z ({w} : Set (LatticePoint d)) ∂((κAbs ^ n) (x - y)) := by
                rw [ih x y]
        _ = (κAbs ^ (n + 1)) (x - y) ({w} : Set (LatticePoint d)) := by
              rw [Kernel.pow_succ_apply_eq_lintegral κAbs n (x - y)
                (measurableSet_singleton w)]

/-- The time-`n` disagreement probability of the coalescent equals
the nonzero mass of the absorbed difference kernel at time `n`. -/
lemma coalescentCurrentDisagreement_eq_absorbedDifferenceNonzeroMass
    {d : ℕ} (ν : PMF (LatticePoint d))
    {p : LatticePoint d → LatticePoint d → ENNReal}
    [hBase : IsMarkovKernel (discreteMatrixKernel p)]
    [hAbs : IsMarkovKernel (discreteMatrixKernel (Absorption.stepMatrix 0 (differenceStepMatrix ν)))]
    {Pcouple : LatticePoint d × LatticePoint d → ProbabilityMeasure Ω'}
    {Z : ℕ → Ω' → LatticePoint d × LatticePoint d}
    [IsMarkovProcessRealization
      (fun n ↦ discreteMatrixKernel (independentCoalescentMatrix p) ^ n) Pcouple Z]
    (hkernel : discreteMatrixKernel p = Kernel.translate ν.toMeasure)
    (n : ℕ) (x y : LatticePoint d) :
    (Pcouple (x, y) : Measure Ω') {ω | (Z n ω).1 ≠ (Z n ω).2} =
      ((discreteMatrixKernel (Absorption.stepMatrix 0 (differenceStepMatrix ν)) ^ n) (x - y))
        {w : LatticePoint d | w ≠ 0} := by
  let κPair : Kernel (LatticePoint d × LatticePoint d) (LatticePoint d × LatticePoint d) :=
    discreteMatrixKernel (independentCoalescentMatrix p)
  let diff : LatticePoint d × LatticePoint d → LatticePoint d := fun s ↦ s.1 - s.2
  let offZero : Set (LatticePoint d) := {w : LatticePoint d | w ≠ 0}
  have hdiff_meas : Measurable diff := Measurable.of_discrete
  let hReal :
      IsMarkovProcessRealization
        (fun n ↦ discreteMatrixKernel (independentCoalescentMatrix p) ^ n) Pcouple Z :=
    inferInstance
  have hdiff_process_meas : Measurable (fun ω ↦ (Z n ω).1 - (Z n ω).2) :=
    hdiff_meas.comp (hReal.measurable_process n)
  -- Proof comment: rewrite disagreement as nonvanishing of the difference process and then push
  -- the time-`n` coalescent law through subtraction.
  rw [coalescentDisagreementEvent_eq_differenceEvent (Z := Z) n]
  have hpreimage :
      {ω | (Z n ω).1 - (Z n ω).2 ≠ 0} =
        (fun ω ↦ (Z n ω).1 - (Z n ω).2) ⁻¹' offZero := by
    ext ω
    simp [offZero]
  rw [hpreimage, ← Measure.map_apply hdiff_process_meas
    (show MeasurableSet offZero from MeasurableSet.of_discrete)]
  have hmap :
      Measure.map (fun ω ↦ (Z n ω).1 - (Z n ω).2) (Pcouple (x, y) : Measure Ω') =
        Measure.map diff ((κPair ^ n) (x, y)) := by
    calc
      Measure.map (fun ω ↦ (Z n ω).1 - (Z n ω).2) (Pcouple (x, y) : Measure Ω') =
          Measure.map diff (Measure.map (Z n) (Pcouple (x, y) : Measure Ω')) := by
            symm
            exact
              (Measure.map_map (μ := (Pcouple (x, y) : Measure Ω'))
                (f := Z n) (g := diff)
                (hf := hReal.measurable_process n) (hg := hdiff_meas))
      _ = Measure.map diff ((κPair ^ n) (x, y)) := by
            rw [hReal.transition_eq (x, y) n]
  rw [hmap]
  simpa [offZero] using
    congrArg
      (fun μ : Measure (LatticePoint d) ↦ μ offZero)
      (coalescentDifferencePow_map_eq_absorbedDifferencePow
        (ν := ν) (p := p) hkernel n x y)

/-- The independent coalescent coupling of a translation-invariant, aperiodic,
irreducible recurrent lattice walk has vanishing tail disagreement probability
from every starting pair. -/
theorem coalescentTailDisagreement_tendsto_zero_of_recurrent
    {d : ℕ} (p : LatticePoint d → LatticePoint d → ENNReal)
    {P : LatticePoint d → ProbabilityMeasure Ω} {X : ℕ → Ω → LatticePoint d}
    {Pcouple : LatticePoint d × LatticePoint d → ProbabilityMeasure Ω'}
    {Z : ℕ → Ω' → LatticePoint d × LatticePoint d}
    [hReal : IsMarkovProcessRealization (fun n ↦ discreteMatrixKernel p ^ n) P X]
    [IsMarkovProcessRealization
      (fun n ↦ discreteMatrixKernel (independentCoalescentMatrix p) ^ n) Pcouple Z]
    [hIrred : Kernel.IsIrreducible (Measure.count : Measure (LatticePoint d)) (discreteMatrixKernel p)]
    (htranslation : IsTranslationInvariantStepMatrix p)
    (hrec : IsRecurrentMarkovChain P X)
    (haperiodic : IsAperiodic (discreteMatrixKernel p)) :
    ∀ x y : LatticePoint d,
      Tendsto
        (fun n ↦
          (Pcouple (x, y) : Measure Ω') (⋃ m ≥ n, {ω | (Z m ω).1 ≠ (Z m ω).2}))
        atTop (nhds 0) := by
  have hbase : IsMarkovKernel (discreteMatrixKernel p) := by
    simpa only [pow_one] using hReal.semigroup.isMarkovKernel 1
  let ν0 : PMF (LatticePoint d) :=
    Measure.toPMF (discreteMatrixKernel p 0) (h := hbase.isProbabilityMeasure 0)
  let q := differenceStepMatrix ν0
  have hkernel : discreteMatrixKernel p = Kernel.translate ν0.toMeasure :=
    (translationInvariantDiscreteKernel_eq_translate p htranslation (hMarkov := hbase)).symm
  have hqstochastic : IsStochasticMatrix q :=
    latticeConvolutionStepMatrix_isStochastic (differenceStepPMF ν0)
  have hq : IsMarkovKernel (discreteMatrixKernel q) :=
    discreteMatrixKernel_isMarkovKernel q hqstochastic
  have hAbs : IsMarkovKernel (discreteMatrixKernel (Absorption.stepMatrix 0 q)) :=
    discreteMatrixKernel_isMarkovKernel _ (Absorption.stepMatrix_isStochastic 0 q hqstochastic)
  let Pq := @Kernel.pathLaw _ _ (discreteMatrixKernel q) hq
  have hqreal : IsMarkovProcessRealization (fun n ↦ discreteMatrixKernel q ^ n) Pq Function.eval :=
    @Kernel.instPathLawRealization _ _ standardBorelSpace_of_discreteMeasurableSpace
      (discreteMatrixKernel q) hq
  have hqrec : IsRecurrentMarkovChain Pq Function.eval :=
    differenceStepMatrix_recurrent_of_baseRecurrent p
      (P := P) (X := X) (hMarkov := hbase) (hDiffReal := hqreal) htranslation hrec haperiodic
  have hreachZero :
      ∀ z : LatticePoint d,
        ∃ n : ℕ, 0 < n ∧ 0 < (discreteMatrixKernel q ^ n) z ({0} : Set (LatticePoint d)) :=
    differenceStepMatrix_reachesZero p (hMarkov := hbase) htranslation haperiodic
  have hhitZero : ∀ z : LatticePoint d, everHitsProbability Pq Function.eval z 0 = 1 :=
    freeDifference_everHitsZero_eq_one ν0 (hReal := hqreal) hqrec hreachZero
  intro x y
  have hcurrentAbs :
      Tendsto
        (fun n ↦ ((discreteMatrixKernel (Absorption.stepMatrix 0 q) ^ n) (x - y))
          {w : LatticePoint d | w ≠ 0}) atTop (nhds 0) :=
    @Absorption.offStateMass_tendsto_zero_of_hit_prob_eq_one
      _ _ _ _ _ _ q Pq Function.eval hqreal 0 hAbs hhitZero (x - y)
  have hcurrent :
      Tendsto
        (fun n ↦ (Pcouple (x, y) : Measure Ω') {ω | (Z n ω).1 ≠ (Z n ω).2})
        atTop (nhds 0) := by
    have hdisagreement (n : ℕ) :
        (Pcouple (x, y) : Measure Ω') {ω | (Z n ω).1 ≠ (Z n ω).2} =
          ((discreteMatrixKernel (Absorption.stepMatrix 0 q) ^ n) (x - y))
            {w : LatticePoint d | w ≠ 0} :=
      coalescentCurrentDisagreement_eq_absorbedDifferenceNonzeroMass ν0
        (p := p) (Pcouple := Pcouple) (Z := Z) (hBase := hbase) (hAbs := hAbs) hkernel n x y
    simp only [hdisagreement]
    exact hcurrentAbs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcurrent ?_ ?_
  · intro n
    simp
  · exact Coalescent.tailDisagreement_le_currentDisagreement (P := Pcouple) (Z := Z)
      (Coalescent.isStochasticMatrix_of_realization (p := p) Pcouple Z) x y

/-- Every realization of the independent coalescent semigroup of an aperiodic,
irreducible recurrent lattice walk with increment law `ν` is a successful Markov coupling. -/
theorem independentCoalescent_isSuccessfulMarkovCoupling_of_latticeWalk
    {d : ℕ} (ν : PMF (LatticePoint d))
    {P : LatticePoint d → ProbabilityMeasure Ω} {X : ℕ → Ω → LatticePoint d}
    {Pcouple : LatticePoint d × LatticePoint d → ProbabilityMeasure Ω'}
    {Z : ℕ → Ω' → LatticePoint d × LatticePoint d}
    [IsMarkovProcessRealization (fun n ↦ Kernel.translate ν.toMeasure ^ n) P X]
    [IsMarkovProcessRealization
      (fun n ↦
        discreteMatrixKernel (independentCoalescentMatrix (latticeConvolutionStepMatrix ν)) ^ n)
      Pcouple Z]
    [Kernel.IsIrreducible
      (Measure.count : Measure (LatticePoint d)) (Kernel.translate ν.toMeasure)]
    (hrec : IsRecurrentMarkovChain P X)
    (haperiodic : IsAperiodic (Kernel.translate ν.toMeasure)) :
    IsSuccessfulMarkovCoupling
      (latticeConvolutionStepMatrix ν) Pcouple Z := by
  have hbaseKernel := latticeConvolutionStepMatrixKernel_eq ν
  have hReal :
      IsMarkovProcessRealization (fun n ↦ discreteMatrixKernel (latticeConvolutionStepMatrix ν) ^ n)
        P X := by
    rw [hbaseKernel]
    infer_instance
  have hIrred : Kernel.IsIrreducible (Measure.count : Measure (LatticePoint d))
      (discreteMatrixKernel (latticeConvolutionStepMatrix ν)) := by
    rw [hbaseKernel]
    infer_instance
  have haperiodic' : IsAperiodic (discreteMatrixKernel (latticeConvolutionStepMatrix ν)) := by
    rwa [hbaseKernel]
  exact
    { toIsMarkovCoupling := Coalescent.isMarkovCoupling (p := latticeConvolutionStepMatrix ν) (P := Pcouple) (Z := Z)
      tail_disagreement_tendsto_zero :=
        coalescentTailDisagreement_tendsto_zero_of_recurrent (latticeConvolutionStepMatrix ν)
          (P := P) (X := X) (Pcouple := Pcouple) (Z := Z) (hReal := hReal) (hIrred := hIrred)
          (latticeConvolutionStepMatrix_isTranslationInvariant ν) hrec haperiodic' }

end ProbabilityTheory

module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

public import ReasLib.Probability.TransitionMatrix
public import ReasLib.Probability.Kernel.Matrix.Reversibility
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.NormNum

/-!
# Gibbs relocation in an urn model

A state records the occupancy counts of a fixed number of balls among finitely
many urns. A step chooses a ball uniformly and resamples its destination with
probability proportional to the urn's Boltzmann weight.

For a positive number of balls the transition matrix is stochastic. On a
nonempty urn space the multinomial law with the Gibbs relocation probabilities
satisfies detailed balance for the chain and is invariant.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open MeasureTheory
open scoped BigOperators Classical ENNReal

noncomputable section

namespace ProbabilityTheory.GibbsUrn

/-- The occupancy states of the `K`-urn model with `N` indistinguishable balls, represented as
weak compositions of `N` indexed by the urns. -/
abbrev State (K N : ℕ) :=
  {η : Fin K → ℕ // η ∈ Finset.piAntidiag Finset.univ N}

/-- The Boltzmann weight `exp (-β W_j)` of the target urn `j`. -/
@[expose] def targetWeight {K : ℕ} (β : ℝ) (W : Fin K → ℝ) (j : Fin K) : ℝ :=
  Real.exp (-β * W j)

/-- The normalizing constant `Z = ∑_j exp (-β W_j)` for the Gibbs relocation law. -/
@[expose] def partitionFunction {K : ℕ} (β : ℝ) (W : Fin K → ℝ) : ℝ :=
  ∑ j : Fin K, targetWeight β W j

/-- The Gibbs relocation law on the urn labels. -/
@[expose] def targetDistribution {K : ℕ} (β : ℝ) (W : Fin K → ℝ) : Fin K → ℝ≥0∞ :=
  fun j ↦ ENNReal.ofReal (targetWeight β W j / partitionFunction β W)

/-- The predicate that `η'` is obtained from `η` by choosing a ball from urn `i` and moving it to
urn `j`. -/
@[expose] def IsSingleBallMove {K N : ℕ} (η η' : State K N) (i j : Fin K) : Prop :=
  0 < η.1 i ∧
    if i = j then
      η' = η
    else
      η'.1 i + 1 = η.1 i ∧ η'.1 j = η.1 j + 1 ∧ ∀ k : Fin K, k ≠ i → k ≠ j → η'.1 k = η.1 k

/-- The one-step transition matrix of the occupancy chain: first choose a ball uniformly, then
resample its destination urn according to the Gibbs law. -/
@[expose] def transitionMatrix (K N : ℕ) (β : ℝ) (W : Fin K → ℝ) :
    State K N → State K N → ℝ≥0∞ :=
  fun η η' ↦
    ∑ i : Fin K,
      (((η.1 i : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) *
        ∑ j : Fin K,
          if IsSingleBallMove η η' i j then targetDistribution β W j else 0

/-- The multinomial Gibbs weight of an occupancy state. -/
@[expose] def occupancyWeight (K N : ℕ) (β : ℝ) (W : Fin K → ℝ) (η : State K N) :
    ℝ≥0∞ :=
  (Nat.multinomial Finset.univ η.1 : ℝ≥0∞) *
    ∏ j : Fin K, targetDistribution β W j ^ η.1 j

-- Proof sketch: the numerator is the finite Boltzmann sum `∑_j exp (-β W_j)`, and `hK` ensures
-- this sum is strictly positive because at least one index contributes a positive exponential term;
-- dividing each Boltzmann factor by this common normalizing constant makes the total mass `1`.
/-- The Gibbs relocation probabilities sum to one when the urn set is nonempty. -/
theorem targetDistribution_sum {K : ℕ} (β : ℝ) (W : Fin K → ℝ) (hK : 0 < K) :
    ∑ j : Fin K, targetDistribution β W j = 1 := by
  obtain ⟨j₀⟩ := Fin.pos_iff_nonempty.mp hK
  have hZ_pos : 0 < partitionFunction β W := by
    -- Proof comment: at least one positive exponential term appears in the finite partition sum.
    unfold partitionFunction
    have hj₀_le :
        targetWeight β W j₀ ≤ ∑ j : Fin K, targetWeight β W j := by
      exact Finset.single_le_sum
        (fun j _ ↦ le_of_lt (by simpa [targetWeight] using Real.exp_pos (-(β * W j))))
        (Finset.mem_univ j₀)
    exact lt_of_lt_of_le
      (by simpa [targetWeight] using Real.exp_pos (-(β * W j₀))) hj₀_le
  have hZ_nonneg : 0 ≤ partitionFunction β W := le_of_lt hZ_pos
  -- Proof comment: after collecting the common denominator, the normalized Boltzmann weights sum
  -- to `Z / Z`.
  simp_rw [targetDistribution]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · have hsum_div :
        (∑ i : Fin K, targetWeight β W i / partitionFunction β W) = 1 := by
      rw [← Finset.sum_div]
      have hsum_ne_zero : (∑ i : Fin K, targetWeight β W i) ≠ 0 := by
        exact ne_of_gt (by simpa [partitionFunction] using hZ_pos)
      rw [partitionFunction, div_self hsum_ne_zero]
    rw [hsum_div]
    norm_num
  · intro j _
    exact div_nonneg
      (le_of_lt (by simpa [targetWeight] using Real.exp_pos (-(β * W j)))) hZ_nonneg

-- Proof sketch: apply the multinomial theorem to the probability vector
-- `targetDistribution β W`; after using `targetDistribution_sum`, the total mass
-- becomes `(∑_j q_j)^N = 1^N = 1`.
/-- For a nonempty urn set, the multinomial Gibbs weights sum to one over the occupancy states. -/
theorem occupancyWeight_sum {K N : ℕ} (β : ℝ) (W : Fin K → ℝ) (hK : 0 < K) :
    ∑ η : State K N, occupancyWeight K N β W η = 1 := by
  -- Proof comment: rewrite the subtype sum as the canonical multinomial expansion over
  -- `Finset.piAntidiag univ N`, then collapse it using that the Gibbs target law has total mass
  -- `1`.
  calc
    ∑ η : State K N, occupancyWeight K N β W η
      = (∑ j : Fin K, targetDistribution β W j) ^ N := by
          symm
          calc
            (∑ j : Fin K, targetDistribution β W j) ^ N
              = ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) N,
                  (Nat.multinomial Finset.univ k : ℝ≥0∞) *
                    ∏ j : Fin K, targetDistribution β W j ^ k j := by
                      simpa using
                        (Finset.sum_pow_eq_sum_piAntidiag
                          (s := (Finset.univ : Finset (Fin K)))
                          (f := targetDistribution β W) N)
            _ = ∑ η : State K N, occupancyWeight K N β W η := by
                  rw [← Finset.sum_attach]
                  simp [State, occupancyWeight]
    _ = 1 := by
          rw [targetDistribution_sum β W hK]
          simp

/-- The multinomial Gibbs probability measure on occupancy states for a nonempty urn set. -/
@[expose] def invariantDistribution (K N : ℕ) (β : ℝ) (W : Fin K → ℝ) (hK : 0 < K) :
    ProbabilityMeasure (State K N) :=
  ⟨(PMF.ofFintype (occupancyWeight K N β W) (occupancyWeight_sum β W hK)).toMeasure,
    inferInstance⟩

/-- The Gibbs invariant distribution assigns each singleton occupancy
state its multinomial Gibbs weight. -/
theorem invariantDistribution_apply_singleton {K N : ℕ} (β : ℝ) (W : Fin K → ℝ)
    (hK : 0 < K) (η : State K N) :
    (invariantDistribution K N β W hK : Measure (State K N)) {η} =
      occupancyWeight K N β W η := by
  -- Proof comment: unfold the PMF-built probability measure and evaluate it on the singleton.
  change (PMF.ofFintype (occupancyWeight K N β W) (occupancyWeight_sum β W hK)).toMeasure {η}
    = occupancyWeight K N β W η
  rw [PMF.toMeasure_apply_singleton _ η (measurableSet_singleton η), PMF.ofFintype_apply]

/-- The off-diagonal occupancy profile obtained by moving one ball
from urn `i` to urn `j`. -/
private def offDiagMovedCounts {K N : ℕ} (η : State K N) (i j : Fin K) :
    Fin K → ℕ :=
  Function.update (Function.update η.1 i (η.1 i - 1)) j (η.1 j + 1)

/-- After the off-diagonal move, the source urn count is decreased by
one. -/
private theorem offDiagMovedCounts_apply_source {K N : ℕ} (η : State K N)
    {i j : Fin K} (hij : i ≠ j) :
    offDiagMovedCounts η i j i = η.1 i - 1 := by
  -- Proof comment: the second update does not touch the source coordinate because `i ≠ j`.
  simp [offDiagMovedCounts, hij]

/-- After the off-diagonal move, the target urn count is increased by
one. -/
private theorem offDiagMovedCounts_apply_target {K N : ℕ} (η : State K N)
    {i j : Fin K} :
    offDiagMovedCounts η i j j = η.1 j + 1 := by
  -- Proof comment: the outer update sets the target coordinate directly.
  simp [offDiagMovedCounts]

/-- Every other urn count is unchanged by an off-diagonal move. -/
private theorem offDiagMovedCounts_apply_other {K N : ℕ} (η : State K N)
    {i j k : Fin K} (hki : k ≠ i) (hkj : k ≠ j) :
    offDiagMovedCounts η i j k = η.1 k := by
  -- Proof comment: both updates miss coordinates different from `i` and `j`.
  simp [offDiagMovedCounts, hki, hkj]

/-- The off-diagonal moved occupancy profile still has total mass
`N`. -/
private theorem offDiagMovedCounts_mem_piAntidiag {K N : ℕ} (η : State K N)
    {i j : Fin K} (hij : i ≠ j) (hi : 0 < η.1 i) :
    offDiagMovedCounts η i j ∈ Finset.piAntidiag Finset.univ N := by
  refine (Finset.mem_piAntidiag).2 ?_
  constructor
  · have hηsum : ∑ k : Fin K, η.1 k = N := (Finset.mem_piAntidiag.mp η.2).1
    -- Proof comment: split the finite sum at the two moved coordinates; the `-1` and `+1`
    -- contributions cancel, while every untouched coordinate stays fixed.
    calc
      ∑ k : Fin K, offDiagMovedCounts η i j k
        = offDiagMovedCounts η i j i +
            Finset.sum ((Finset.univ : Finset (Fin K)).erase i) (offDiagMovedCounts η i j) := by
              symm
              exact Finset.add_sum_erase (s := (Finset.univ : Finset (Fin K)))
                (f := offDiagMovedCounts η i j) (h := Finset.mem_univ i)
      _ = (η.1 i - 1) +
            (offDiagMovedCounts η i j j +
              Finset.sum (((Finset.univ : Finset (Fin K)).erase i).erase j)
                (offDiagMovedCounts η i j)) := by
              rw [offDiagMovedCounts_apply_source η hij]
              congr 1
              symm
              exact Finset.add_sum_erase (s := ((Finset.univ : Finset (Fin K)).erase i))
                (f := offDiagMovedCounts η i j)
                (h := Finset.mem_erase.mpr ⟨fun hji ↦ hij hji.symm, by simp⟩)
      _ = (η.1 i - 1) +
            ((η.1 j + 1) +
              Finset.sum (((Finset.univ : Finset (Fin K)).erase i).erase j) η.1) := by
              rw [offDiagMovedCounts_apply_target η]
              congr 2
              refine Finset.sum_congr rfl ?_
              intro k hk
              have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
              have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              rw [offDiagMovedCounts_apply_other η hki hkj]
      _ = η.1 i +
            (η.1 j + Finset.sum (((Finset.univ : Finset (Fin K)).erase i).erase j) η.1) := by
              omega
      _ = η.1 i + Finset.sum ((Finset.univ : Finset (Fin K)).erase i) η.1 := by
            congr 1
            exact Finset.add_sum_erase (s := ((Finset.univ : Finset (Fin K)).erase i))
              (f := η.1)
              (h := Finset.mem_erase.mpr ⟨fun hji ↦ hij hji.symm, by simp⟩)
      _ = ∑ k : Fin K, η.1 k := by
            exact Finset.add_sum_erase (s := (Finset.univ : Finset (Fin K)))
              (f := η.1) (h := Finset.mem_univ i)
      _ = N := hηsum
  · intro k _
    exact Finset.mem_univ k

/-- The bundled occupancy state obtained by moving one ball from urn
`i` to urn `j`. -/
private def offDiagMovedState {K N : ℕ} (η : State K N) (i j : Fin K)
    (hij : i ≠ j) (hi : 0 < η.1 i) : State K N :=
  ⟨offDiagMovedCounts η i j, offDiagMovedCounts_mem_piAntidiag η hij hi⟩

/-- Any source urn with at least one ball admits the claimed single
ball move to any target urn. -/
private theorem singleBallMove_exists {K N : ℕ} {η : State K N} {i j : Fin K}
    (hi : 0 < η.1 i) :
    ∃ η' : State K N, IsSingleBallMove η η' i j := by
  by_cases hij : i = j
  · subst hij
    -- Proof comment: on the diagonal, choosing and replacing a ball in the same urn leaves the
    -- occupancy profile unchanged.
    exact ⟨η, by simp [IsSingleBallMove, hi]⟩
  · refine ⟨offDiagMovedState η i j hij hi, ?_⟩
    have hsource :
        (offDiagMovedState η i j hij hi).1 i + 1 = η.1 i := by
      -- Proof comment: subtracting one from a positive occupancy count and then adding one
      -- recovers the original count.
      change offDiagMovedCounts η i j i + 1 = η.1 i
      rw [offDiagMovedCounts_apply_source η hij]
      omega
    refine ⟨hi, ?_⟩
    -- Proof comment: the bundled moved state has exactly the expected source, target, and
    -- untouched coordinates.
    simpa [IsSingleBallMove, hij, offDiagMovedState] using
      (And.intro hsource
        (And.intro
          (offDiagMovedCounts_apply_target η)
          (fun k hki hkj ↦ offDiagMovedCounts_apply_other η hki hkj)))

/-- For fixed `i` and `j`, the resulting moved occupancy state is
unique. -/
private theorem singleBallMove_unique {K N : ℕ} {η η₁ η₂ : State K N}
    {i j : Fin K} (h₁ : IsSingleBallMove η η₁ i j)
    (h₂ : IsSingleBallMove η η₂ i j) :
    η₁ = η₂ := by
  by_cases hij : i = j
  · rcases h₁ with ⟨-, h₁'⟩
    rcases h₂ with ⟨-, h₂'⟩
    have hη₁ : η₁ = η := by simpa [hij] using h₁'
    have hη₂ : η₂ = η := by simpa [hij] using h₂'
    exact hη₁.trans hη₂.symm
  · rcases h₁ with ⟨-, h₁'⟩
    rcases h₂ with ⟨-, h₂'⟩
    rcases (by simpa [hij] using h₁' :
      η₁.1 i + 1 = η.1 i ∧ η₁.1 j = η.1 j + 1 ∧
        ∀ k : Fin K, k ≠ i → k ≠ j → η₁.1 k = η.1 k) with
      ⟨hi₁, hj₁, hrest₁⟩
    rcases (by simpa [hij] using h₂' :
      η₂.1 i + 1 = η.1 i ∧ η₂.1 j = η.1 j + 1 ∧
        ∀ k : Fin K, k ≠ i → k ≠ j → η₂.1 k = η.1 k) with
      ⟨hi₂, hj₂, hrest₂⟩
    apply Subtype.ext
    ext k
    by_cases hki : k = i
    · subst hki
      omega
    by_cases hkj : k = j
    · subst hkj
      exact hj₁.trans hj₂.symm
    · exact (hrest₁ k hki hkj).trans (hrest₂ k hki hkj).symm

/-- Summing a constant contribution over all moved occupancy states
for fixed `i` and `j` leaves exactly one copy when urn `i` is nonempty. -/
private theorem sum_singleBallMove {K N : ℕ} {η : State K N} {i j : Fin K}
    (a : ℝ≥0∞) :
    ∑ η' : State K N, (if IsSingleBallMove η η' i j then a else 0) =
      if 0 < η.1 i then a else 0 := by
  classical
  by_cases hi : 0 < η.1 i
  · obtain ⟨η₀, hη₀⟩ := singleBallMove_exists (i := i) (j := j) hi
    rw [ite_eq_left hi]
    calc
      ∑ η' : State K N, (if IsSingleBallMove η η' i j then a else 0)
          = if IsSingleBallMove η η₀ i j then a else 0 := by
            refine Finset.sum_eq_single η₀ ?_ ?_
            · intro η' _ hη'
              by_cases hmove : IsSingleBallMove η η' i j
              · exfalso
                exact hη' (singleBallMove_unique hmove hη₀)
              · simp [hmove]
            · intro hη₀_mem
              exact False.elim (hη₀_mem (Finset.mem_univ η₀))
      _ = a := by simp [hη₀]
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero ?_
    intro η' _
    by_cases hmove : IsSingleBallMove η η' i j
    · rcases hmove with ⟨hi', -⟩
      exact False.elim (hi hi')
    · simp [hmove]

/-- Reversing a single-ball move swaps the source and target urns. -/
private theorem singleBallMove_reverse {K N : ℕ} {η η' : State K N}
    {i j : Fin K} (hij : i ≠ j) (hmove : IsSingleBallMove η η' i j) :
    IsSingleBallMove η' η j i := by
  rcases hmove with ⟨hi, hmove⟩
  have hmove' : η'.1 i + 1 = η.1 i ∧ η'.1 j = η.1 j + 1 ∧
      ∀ k : Fin K, k ≠ i → k ≠ j → η'.1 k = η.1 k := by
    simpa [hij] using hmove
  rcases hmove' with ⟨hiCoord, hjCoord, hrest⟩
  refine ⟨by
    -- Proof comment: the target urn contains one more ball after the move, so it is nonempty in
    -- the reverse move.
    rw [hjCoord]
    exact Nat.succ_pos _, ?_⟩
  -- Proof comment: the reverse move swaps the decrement and increment coordinates.
  simp [hij.symm, hiCoord, hjCoord]
  intro k hkj hki
  exact (hrest k hki hkj).symm

/-- The single-ball move relation is symmetric after swapping the
source and target urns. -/
private theorem singleBallMove_iff_reverse {K N : ℕ} {η η' : State K N}
    {i j : Fin K} :
    IsSingleBallMove η η' i j ↔ IsSingleBallMove η' η j i := by
  by_cases hij : i = j
  · subst hij
    constructor
    · rintro ⟨hi, hdiag⟩
      -- Proof comment: a diagonal move forces `η' = η`, so reversing it changes nothing.
      have hη' : η' = η := by simpa using hdiag
      subst η'
      simp [IsSingleBallMove, hi]
    · rintro ⟨hi, hdiag⟩
      -- Proof comment: the same diagonal normalization works in the reverse direction.
      have hη : η = η' := by simpa using hdiag
      subst η'
      simp [IsSingleBallMove, hi]
  · constructor
    · exact singleBallMove_reverse hij
    · exact singleBallMove_reverse (fun hji ↦ hij hji.symm)

/-- Splitting a finite product over `Fin K` into two distinguished
coordinates and the untouched remainder. -/
private theorem prodSplitTwoCoords {K : ℕ} {α : Type*} [CommMonoid α]
    (g : Fin K → α) {i j : Fin K} (hij : i ≠ j) :
    (∏ k : Fin K, g k) =
      g i * (g j *
        Finset.prod (((Finset.univ : Finset (Fin K)).erase i).erase j) g) := by
  -- Proof comment: peel off the source factor `i`, then peel off the target factor `j` from the
  -- remaining product over `univ.erase i`.
  calc
    (∏ k : Fin K, g k) = g i * (((Finset.univ : Finset (Fin K)).erase i).prod g) := by
      symm
      exact Finset.mul_prod_erase (s := (Finset.univ : Finset (Fin K))) (f := g)
        (h := Finset.mem_univ i)
    _ = g i * (g j * ((((Finset.univ : Finset (Fin K)).erase i).erase j).prod g)) := by
      rw [← Finset.mul_prod_erase
        (s := ((Finset.univ : Finset (Fin K)).erase i)) (f := g)
        (h := Finset.mem_erase.mpr ⟨fun hji ↦ hij hji.symm, by simp⟩)]

/-- The factorial product splits into two distinguished urn factors and the remaining factors. -/
private theorem factorialProdSplitTwoCoords {K : ℕ} (f : Fin K → ℕ) {i j : Fin K}
    (hij : i ≠ j) :
    (∏ k : Fin K, Nat.factorial (f k)) =
      Nat.factorial (f i) *
        (Nat.factorial (f j) *
          Finset.prod (((Finset.univ : Finset (Fin K)).erase i).erase j)
            (fun k ↦ Nat.factorial (f k))) := by
  -- Proof comment: this specializes the generic two-coordinate product split to the factorial
  -- normal form used by the multinomial identity.
  simpa using prodSplitTwoCoords (g := fun k ↦ Nat.factorial (f k)) hij

/-- The factorial contribution of the untouched urns is unchanged by a
single off-diagonal move. -/
private theorem moveFactorialRest {K N : ℕ} {η η' : State K N} {i j : Fin K}
    (hrest : ∀ k : Fin K, k ≠ i → k ≠ j → η'.1 k = η.1 k) :
    Finset.prod (((Finset.univ : Finset (Fin K)).erase i).erase j)
        (fun k ↦ Nat.factorial (η'.1 k)) =
      Finset.prod (((Finset.univ : Finset (Fin K)).erase i).erase j)
        (fun k ↦ Nat.factorial (η.1 k)) := by
  -- Proof comment: factorials of all urns away from the source and target coordinates are
  -- unchanged by the move.
  refine Finset.prod_congr rfl ?_
  intro k hk
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  rw [hrest k hki hkj]

/-- For a single-ball move, the original multinomial coefficient times the source count equals
the new coefficient times the new destination count. -/
private theorem moveMultinomialBalanceNat {K N : ℕ} {η η' : State K N}
    {i j : Fin K} (hmove : IsSingleBallMove η η' i j) :
    Nat.multinomial Finset.univ η.1 * η.1 i =
      Nat.multinomial Finset.univ η'.1 * η'.1 j := by
  by_cases hij : i = j
  · rcases hmove with ⟨hi, hdiag⟩
    have hη' : η' = η := by simpa [IsSingleBallMove, hi, hij] using hdiag
    subst hη'
    subst hij
    rfl
  · rcases hmove with ⟨hi, hmove'⟩
    have hmove'' :
        η'.1 i + 1 = η.1 i ∧ η'.1 j = η.1 j + 1 ∧
          ∀ k : Fin K, k ≠ i → k ≠ j → η'.1 k = η.1 k := by
      simpa [IsSingleBallMove, hij] using hmove'
    rcases hmove'' with ⟨hiCoord, hjCoord, hrest⟩
    set rest : ℕ :=
      Finset.prod (((Finset.univ : Finset (Fin K)).erase i).erase j)
        (fun k ↦ Nat.factorial (η.1 k))
    have hrestFactorial :
        Finset.prod (((Finset.univ : Finset (Fin K)).erase i).erase j)
            (fun k ↦ Nat.factorial (η'.1 k)) =
          rest := by
      -- Proof comment: the off-diagonal move leaves all untouched factorial factors unchanged.
      simpa [rest] using moveFactorialRest (η := η) (η' := η') (i := i) (j := j) hrest
    have hprodη :
        ∏ k : Fin K, Nat.factorial (η.1 k) =
          Nat.factorial (η.1 i) * (Nat.factorial (η.1 j) * rest) := by
      -- Proof comment: isolate the two moved coordinates from the factorial product of `η`.
      simpa [rest] using factorialProdSplitTwoCoords (f := η.1) hij
    have hprodη' :
        ∏ k : Fin K, Nat.factorial (η'.1 k) =
          Nat.factorial (η'.1 i) * (Nat.factorial (η'.1 j) * rest) := by
      -- Proof comment: the same split for `η'` uses the unchanged untouched factorial product.
      calc
        ∏ k : Fin K, Nat.factorial (η'.1 k)
          = Nat.factorial (η'.1 i) *
              (Nat.factorial (η'.1 j) *
                Finset.prod (((Finset.univ : Finset (Fin K)).erase i).erase j)
                  (fun k ↦ Nat.factorial (η'.1 k))) := by
              simpa using factorialProdSplitTwoCoords (f := η'.1) hij
        _ = Nat.factorial (η'.1 i) * (Nat.factorial (η'.1 j) * rest) := by
              rw [hrestFactorial]
    have hsumη : ∑ k : Fin K, η.1 k = N := (Finset.mem_piAntidiag.mp η.2).1
    have hsumη' : ∑ k : Fin K, η'.1 k = N := (Finset.mem_piAntidiag.mp η'.2).1
    have hspec :
        (Nat.factorial (η.1 i) * (Nat.factorial (η.1 j) * rest)) *
            Nat.multinomial Finset.univ η.1 =
          (Nat.factorial (η'.1 i) * (Nat.factorial (η'.1 j) * rest)) *
            Nat.multinomial Finset.univ η'.1 := by
      -- Proof comment: both split factorial products realize the same total factorial `N!`.
      calc
        (Nat.factorial (η.1 i) * (Nat.factorial (η.1 j) * rest)) *
            Nat.multinomial Finset.univ η.1
          = Nat.factorial (∑ k ∈ (Finset.univ : Finset (Fin K)), η.1 k) := by
              simpa [hprodη] using (Nat.multinomial_spec (Finset.univ : Finset (Fin K)) η.1)
        _ = Nat.factorial N := by simpa using congrArg Nat.factorial hsumη
        _ = Nat.factorial (∑ k ∈ (Finset.univ : Finset (Fin K)), η'.1 k) := by
              simpa using (congrArg Nat.factorial hsumη').symm
        _ = (Nat.factorial (η'.1 i) * (Nat.factorial (η'.1 j) * rest)) *
              Nat.multinomial Finset.univ η'.1 := by
              simpa [hprodη'] using
                (Nat.multinomial_spec (Finset.univ : Finset (Fin K)) η'.1).symm
    have hcommon :
        (Nat.factorial (η'.1 i) * (Nat.factorial (η.1 j) * rest)) *
            (Nat.multinomial Finset.univ η.1 * η.1 i) =
          (Nat.factorial (η'.1 i) * (Nat.factorial (η.1 j) * rest)) *
            (Nat.multinomial Finset.univ η'.1 * η'.1 j) := by
      -- Proof comment: rewrite the moved factorials with `Nat.factorial_succ` so both sides share
      -- the same untouched common factor.
      calc
        (Nat.factorial (η'.1 i) * (Nat.factorial (η.1 j) * rest)) *
            (Nat.multinomial Finset.univ η.1 * η.1 i)
          = (Nat.factorial (η.1 i) * (Nat.factorial (η.1 j) * rest)) *
              Nat.multinomial Finset.univ η.1 := by
              rw [← hiCoord, Nat.factorial_succ]
              simp [mul_assoc, mul_left_comm, mul_comm]
        _ = (Nat.factorial (η'.1 i) * (Nat.factorial (η'.1 j) * rest)) *
              Nat.multinomial Finset.univ η'.1 := hspec
        _ = (Nat.factorial (η'.1 i) * (Nat.factorial (η.1 j) * rest)) *
              (Nat.multinomial Finset.univ η'.1 * η'.1 j) := by
              rw [hjCoord, Nat.factorial_succ]
              simp [mul_assoc, mul_left_comm, mul_comm]
    have hcommon_pos :
        0 < (Nat.factorial (η'.1 i) * (Nat.factorial (η.1 j) * rest)) := by
      -- Proof comment: every factorial factor is positive, hence so is their finite product.
      refine Nat.mul_pos (Nat.factorial_pos _) ?_
      refine Nat.mul_pos (Nat.factorial_pos _) ?_
      dsimp [rest]
      exact Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
    exact Nat.eq_of_mul_eq_mul_left hcommon_pos hcommon

/-- Isolating the two moved coordinates in the Gibbs target product. -/
private theorem targetProductSplitTwoCoords {K : ℕ} (q : Fin K → ℝ≥0∞) (f : Fin K → ℕ)
    {i j : Fin K} (hij : i ≠ j) :
    (∏ k : Fin K, q k ^ f k) =
      q i ^ f i *
        (q j ^ f j *
          Finset.prod (((Finset.univ : Finset (Fin K)).erase i).erase j) (fun k ↦ q k ^ f k)) := by
  -- Proof comment: this is exactly the generic two-coordinate product split specialized to the
  -- Gibbs factors `q k ^ f k`.
  simpa using prodSplitTwoCoords (g := fun k ↦ q k ^ f k) hij

/-- The untouched Gibbs target factors agree before and after a single
off-diagonal move. -/
private theorem moveTargetProductRest {K N : ℕ} (β : ℝ) (W : Fin K → ℝ)
    {η η' : State K N} {i j : Fin K}
    (hrest : ∀ k : Fin K, k ≠ i → k ≠ j → η'.1 k = η.1 k) :
    Finset.prod (((Finset.univ : Finset (Fin K)).erase i).erase j)
        (fun k ↦ targetDistribution β W k ^ η'.1 k) =
      Finset.prod (((Finset.univ : Finset (Fin K)).erase i).erase j)
        (fun k ↦ targetDistribution β W k ^ η.1 k) := by
  -- Proof comment: every factor in the remainder product lies away from the moved coordinates, so
  -- `hrest` identifies the source and target exponents pointwise.
  refine Finset.prod_congr rfl ?_
  intro k hk
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  rw [hrest k hki hkj]

/-- A single-ball move preserves the multinomial coefficient after the
chosen-source factor is transferred to the destination count. -/
private theorem moveMultinomialBalance {K N : ℕ} {η η' : State K N}
    {i j : Fin K} (hmove : IsSingleBallMove η η' i j) :
    (Nat.multinomial Finset.univ η.1 : ℝ≥0∞) * η.1 i =
      (Nat.multinomial Finset.univ η'.1 : ℝ≥0∞) * η'.1 j := by
  -- Proof comment: first prove the factorial identity in `ℕ`, then cast it to `ℝ≥0∞`.
  exact_mod_cast moveMultinomialBalanceNat hmove

/-- A single-ball move shifts exactly one Gibbs target factor from the
source urn to the destination urn. -/
private theorem moveTargetProductBalance {K N : ℕ} (β : ℝ) (W : Fin K → ℝ)
    {η η' : State K N} {i j : Fin K} (hmove : IsSingleBallMove η η' i j) :
    (∏ k : Fin K, targetDistribution β W k ^ η.1 k) * targetDistribution β W j =
      (∏ k : Fin K, targetDistribution β W k ^ η'.1 k) *
        targetDistribution β W i := by
  by_cases hij : i = j
  · rcases hmove with ⟨hi, hdiag⟩
    have hη' : η' = η := by simpa [IsSingleBallMove, hi, hij] using hdiag
    subst hη'
    subst hij
    rfl
  · rcases hmove with ⟨hi, hmove'⟩
    have hmove'' :
        η'.1 i + 1 = η.1 i ∧ η'.1 j = η.1 j + 1 ∧
          ∀ k : Fin K, k ≠ i → k ≠ j → η'.1 k = η.1 k := by
      simpa [IsSingleBallMove, hij] using hmove'
    rcases hmove'' with ⟨hiCoord, hjCoord, hrest⟩
    have hrestProd :=
      moveTargetProductRest (β := β) (W := W) (η := η) (η' := η')
        (i := i) (j := j) hrest
    -- Proof comment: rewrite both target products into the moved coordinates and the shared rest
    -- product, then use `pow_succ` on the shifted source and target exponents.
    rw [targetProductSplitTwoCoords (q := targetDistribution β W) (f := η.1) hij]
    rw [targetProductSplitTwoCoords (q := targetDistribution β W) (f := η'.1) hij]
    rw [hrestProd, ← hiCoord, hjCoord]
    simp [pow_succ, mul_assoc, mul_left_comm, mul_comm]

/-- The full occupancy weight satisfies detailed balance along a
single-ball move. -/
private theorem occupancyWeightMoveBalance {K N : ℕ} (β : ℝ) (W : Fin K → ℝ)
    {η η' : State K N} {i j : Fin K} (hmove : IsSingleBallMove η η' i j) :
    occupancyWeight K N β W η * η.1 i * targetDistribution β W j =
      occupancyWeight K N β W η' * η'.1 j * targetDistribution β W i := by
  -- Proof comment: unfold the occupancy weight into its multinomial and Gibbs-factor pieces, then
  -- transport each piece across the single-ball move with the two balance lemmas.
  calc
    occupancyWeight K N β W η * η.1 i * targetDistribution β W j
      = ((Nat.multinomial Finset.univ η.1 : ℝ≥0∞) * η.1 i) *
          ((∏ k : Fin K, targetDistribution β W k ^ η.1 k) *
            targetDistribution β W j) := by
              simp [occupancyWeight, mul_assoc, mul_left_comm, mul_comm]
    _ = ((Nat.multinomial Finset.univ η'.1 : ℝ≥0∞) * η'.1 j) *
          ((∏ k : Fin K, targetDistribution β W k ^ η'.1 k) *
            targetDistribution β W i) := by
              rw [moveMultinomialBalance hmove, moveTargetProductBalance β W hmove]
    _ = occupancyWeight K N β W η' * η'.1 j * targetDistribution β W i := by
          simp [occupancyWeight, mul_assoc, mul_left_comm, mul_comm]

/-- The `π(η)`-weighted `(i,j)` transition term matches the reversed
`π(η')`-weighted `(j,i)` term. -/
private theorem transitionTermBalance {K N : ℕ} (β : ℝ) (W : Fin K → ℝ)
    {η η' : State K N} {i j : Fin K} :
    occupancyWeight K N β W η *
        ((((η.1 i : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) *
          (if IsSingleBallMove η η' i j then targetDistribution β W j else 0)) =
      occupancyWeight K N β W η' *
        ((((η'.1 j : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) *
          (if IsSingleBallMove η' η j i then targetDistribution β W i else 0)) := by
  by_cases hmove : IsSingleBallMove η η' i j
  · have hmoveRev : IsSingleBallMove η' η j i :=
      (singleBallMove_iff_reverse).mp hmove
    -- Proof comment: when the move is present, both indicator terms are active and the remaining
    -- equality is exactly the occupancy-weight balance multiplied by the common factor `N⁻¹`.
    calc
      occupancyWeight K N β W η *
          ((((η.1 i : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) *
            (if IsSingleBallMove η η' i j then targetDistribution β W j else 0))
        = (occupancyWeight K N β W η * η.1 i * targetDistribution β W j) *
            (N : ℝ≥0∞)⁻¹ := by
              simp [hmove, div_eq_mul_inv, mul_left_comm, mul_comm]
      _ = (occupancyWeight K N β W η' * η'.1 j * targetDistribution β W i) *
            (N : ℝ≥0∞)⁻¹ := by
              rw [occupancyWeightMoveBalance β W hmove]
      _ = occupancyWeight K N β W η' *
            ((((η'.1 j : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) *
              (if IsSingleBallMove η' η j i then
                targetDistribution β W i else 0)) := by
              simp [hmoveRev, div_eq_mul_inv, mul_left_comm, mul_comm]
  · have hmoveRev : ¬ IsSingleBallMove η' η j i := by
      simpa [singleBallMove_iff_reverse] using hmove
    -- Proof comment: when no move connects `η` to `η'`, both indicators vanish after reversing
    -- the move relation.
    simp [hmove, hmoveRev]

-- For positive `N`, an occupancy requires at least one urn. Its choice weights sum to one
-- because the counts sum to `N`, and the Gibbs relocation probabilities also sum to one.
/-- With a positive ball count, every row of the Gibbs urn transition matrix sums to one. -/
theorem transitionMatrix_isStochastic {K N : ℕ} (β : ℝ) (W : Fin K → ℝ)
    (hN : 0 < N) :
    IsStochasticMatrix (transitionMatrix K N β W) := by
  intro η
  by_cases hK : 0 < K
  · have hηsum : ∑ i : Fin K, η.1 i = N := (Finset.mem_piAntidiag.mp η.2).1
    rw [tsum_fintype]
    calc
      ∑ η' : State K N, transitionMatrix K N β W η η'
          = ∑ i : Fin K,
              (((η.1 i : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) *
                ∑ j : Fin K, (if 0 < η.1 i then targetDistribution β W j else 0) := by
              -- Proof comment: swap the finite sums and use the uniqueness of the moved occupancy
              -- state for fixed `i` and `j`.
              simp_rw [transitionMatrix]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [← Finset.mul_sum]
              rw [Finset.sum_comm]
              simp_rw [sum_singleBallMove]
      _ = ∑ i : Fin K, (((η.1 i : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            by_cases hi : 0 < η.1 i
            · simp [hi, targetDistribution_sum β W hK]
            · have hzero : η.1 i = 0 := Nat.eq_zero_of_not_pos hi
              simp [hzero]
      _ = ((∑ i : Fin K, η.1 i : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) := by
            simp_rw [div_eq_mul_inv]
            rw [Nat.cast_sum]
            rw [← Finset.sum_mul]
      _ = (N : ℝ≥0∞) / (N : ℝ≥0∞) := by rw [hηsum]
      _ = 1 := by
            have hN0 : (N : ℝ≥0∞) ≠ 0 := by
              exact_mod_cast (Nat.ne_of_gt hN)
            exact ENNReal.div_self hN0 ENNReal.coe_ne_top
  · exfalso
    have hηsum : (∑ i : Fin K, η.1 i) = N := (Finset.mem_piAntidiag.mp η.2).1
    have hK0 : K = 0 := Nat.eq_zero_of_not_pos hK
    have : 0 = N := by
      cases hK0
      simpa using hηsum
    exact (Nat.ne_of_gt hN) this.symm

-- Proof sketch: compare the detailed-balance weights of two occupancies connected by a single-ball
-- move. The multinomial coefficient changes by the usual ratio `η i / (η' j)`, which cancels the
-- factor coming from choosing a ball in urn `i`, while the Gibbs factor contributes exactly the
-- destination probability `exp (-β W_j) / Z`.
/-- For positive urn and ball counts, the multinomial Gibbs law reverses the occupancy kernel
whose relocation probabilities are proportional to `exp (-β W_j)`. Consequently the law
is invariant for the occupancy chain. -/
theorem kernel_isReversible {K N : ℕ} (β : ℝ) (W : Fin K → ℝ)
    (hK : 0 < K) (hN : 0 < N) :
    Kernel.IsReversible (discreteMatrixKernel (transitionMatrix K N β W))
      (invariantDistribution K N β W hK : Measure (State K N)) := by
  -- Detailed balance also holds for zero balls.
  clear hN
  -- Proof comment: prove singleton detailed balance by expanding the transition matrix into its
  -- double finite sum and applying the termwise balance lemma before swapping the two indices.
  refine discreteMatrixKernel_isReversible_of_detailedBalance ?_
  intro η η'
  rw [invariantDistribution_apply_singleton β W hK η,
    invariantDistribution_apply_singleton β W hK η']
  calc
    transitionMatrix K N β W η η' * occupancyWeight K N β W η
      = ∑ i : Fin K, ∑ j : Fin K,
          occupancyWeight K N β W η *
            ((((η.1 i : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) *
              (if IsSingleBallMove η η' i j then targetDistribution β W j else 0)) := by
              simp [transitionMatrix, Finset.mul_sum, mul_comm]
    _ = ∑ i : Fin K, ∑ j : Fin K,
          occupancyWeight K N β W η' *
            ((((η'.1 j : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) *
              (if IsSingleBallMove η' η j i then targetDistribution β W i else 0)) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              refine Finset.sum_congr rfl ?_
              intro j _
              exact transitionTermBalance β W (η := η) (η' := η') (i := i) (j := j)
    _ = ∑ j : Fin K, ∑ i : Fin K,
          occupancyWeight K N β W η' *
            ((((η'.1 j : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) *
              (if IsSingleBallMove η' η j i then targetDistribution β W i else 0)) := by
              rw [Finset.sum_comm]
    _ = transitionMatrix K N β W η' η * occupancyWeight K N β W η' := by
          simp [transitionMatrix, Finset.mul_sum, mul_comm]

-- Singleton detailed balance converts each column sum into a stochastic row sum.
/-- For positive urn and ball counts, the multinomial Gibbs law is invariant for the occupancy kernel. -/
theorem invariantDistribution_isInvariant {K N : ℕ} (β : ℝ) (W : Fin K → ℝ)
    (hK : 0 < K) (hN : 0 < N) :
    Kernel.Invariant (discreteMatrixKernel (transitionMatrix K N β W))
      (invariantDistribution K N β W hK : Measure (State K N)) := by
  let μ : Measure (State K N) := invariantDistribution K N β W hK
  let p := transitionMatrix K N β W
  have hbal := discreteMatrixKernel_detailedBalance_of_isReversible
    (kernel_isReversible β W hK hN)
  have hrow := transitionMatrix_isStochastic (N := N) β W hN
  apply (discreteMatrixKernel_invariant_iff p μ).mpr
  intro j
  calc
    (∑' i, μ {i} * p i j) = ∑' i, p j i * μ {j} := by
      exact tsum_congr fun i ↦ (mul_comm _ _).trans (hbal i j)
    _ = μ {j} := by rw [ENNReal.tsum_mul_right, hrow j, one_mul]

end ProbabilityTheory.GibbsUrn

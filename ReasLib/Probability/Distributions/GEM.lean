/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.StickBreaking
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability
import Mathlib.Tactic.NormNum
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# GEM distributions

The two-parameter GEM law is the distribution of the weights produced
by breaking a stick using independent beta fractions. For `0 ≤ α < 1`
and `θ > -α`, the zero-indexed fraction `n` has shapes `1 - α` and
`θ + (n + 1) α`. At `α = 0` the fractions are identically distributed
with law `Beta(1, θ)`. The module proves continuity of the stick-breaking
map and identifies the one-parameter law obtained from any independent
sequence with these common marginals.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 24.
-/

public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace ProbabilityTheory

-- Proof sketch: since `α ∈ [0, 1)` and `θ > -α`, the quantity `θ + (n + 1) * α` is bounded below
-- by `θ + α`, which is positive; this is the positivity needed for the second Beta parameter.
-- The exposed product equation uses this proof through the bundled coordinate measure.
set_option backward.privateInPublic true in
/-- The second Beta shape parameter in the GEM construction is positive in every coordinate. -/
private theorem gemBetaSecondShape_pos (α θ : ℝ) (hα_nonneg : 0 ≤ α) (hθα : -α < θ) (n : ℕ) :
    0 < θ + ((n : ℝ) + 1) * α := by
  have hn : 0 ≤ (n : ℝ) := by
    exact_mod_cast Nat.zero_le n
  linarith [mul_nonneg hn hα_nonneg]

-- The exposed product equation refers to this private coordinate law.
set_option backward.privateInPublic true in
/-- The `n`th independent Beta coordinate used in the GEM stick-breaking construction. -/
private noncomputable def gemBetaCoordinateLaw (α θ : ℝ) (hα_nonneg : 0 ≤ α) (hα_lt_one : α < 1)
    (hθα : -α < θ) (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨betaMeasure (1 - α) (θ + ((n : ℝ) + 1) * α),
    isProbabilityMeasureBeta (sub_pos.mpr hα_lt_one)
      (gemBetaSecondShape_pos α θ hα_nonneg hθα n)⟩

/-- The stick-breaking map associated with the infinite Beta coordinate sequence in the GEM
construction. -/
@[expose] def gemStickBreaking (v : ℕ → ℝ) : ℕ → ℝ :=
  fun k ↦ (Finset.range k).prod (fun i ↦ 1 - v i) * v k

-- The product equation uses the private family of bundled Beta coordinate measures.
set_option backward.privateInPublic true in
/-- The infinite product law of the independent Beta coordinates appearing in the GEM
stick-breaking construction. -/
@[expose] noncomputable def gemBetaProductLaw (α θ : ℝ) (hα_nonneg : 0 ≤ α) (hα_lt_one : α < 1)
    (hθα : -α < θ) : ProbabilityMeasure (ℕ → ℝ) :=
  ⟨Measure.infinitePi fun n ↦ (gemBetaCoordinateLaw α θ hα_nonneg hα_lt_one hθα n : Measure ℝ),
    inferInstance⟩

-- Proof sketch: measurability into the product space reduces to measurability of each coordinate;
-- each coordinate is a finite product of measurable coordinate projections and measurable algebraic
-- operations.
/-- The GEM stick-breaking map is measurable. -/
theorem measurable_gemStickBreaking :
    Measurable (gemStickBreaking : (ℕ → ℝ) → ℕ → ℝ) := by
  refine Measurable.of_eval fun k ↦ ?_
  simp [gemStickBreaking]
  measurability

/-- For `α ∈ [0,1)` and `θ > -α`, the GEM distribution with
parameters `(α, θ)` is the law of the stick-breaking sequence built from independent Beta
variables with shapes `(1 - α, θ + (n + 1) * α)`. -/
@[expose] noncomputable def gemDistribution (α θ : ℝ) (hα_nonneg : 0 ≤ α) (hα_lt_one : α < 1)
    (hθα : -α < θ) : ProbabilityMeasure (ℕ → ℝ) :=
  (gemBetaProductLaw α θ hα_nonneg hα_lt_one hθα).map
    gemStickBreaking

-- Proof sketch: unfold `gemDistribution` as the pushforward of `gemBetaProductLaw` by
-- `gemStickBreaking`, then apply `ProbabilityMeasure.map_apply`.
/-- The GEM law evaluates measurable sets by pulling them back along the stick-breaking map. -/
theorem gemDistribution_apply (α θ : ℝ) (hα_nonneg : 0 ≤ α) (hα_lt_one : α < 1)
    (hθα : -α < θ) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) :
    gemDistribution α θ hα_nonneg hα_lt_one hθα A =
      gemBetaProductLaw α θ hα_nonneg hα_lt_one hθα (gemStickBreaking ⁻¹' A) := by
  simpa [gemDistribution] using
    (gemBetaProductLaw α θ hα_nonneg hα_lt_one hθα).map_apply
      measurable_gemStickBreaking.aemeasurable hA

-- Proof sketch: unfold `gemStickBreaking`; the `k`th coordinate is defined by multiplying the
-- residual factors from the previous breaks and then taking the `k`th break proportion.
/-- The `k`th GEM stick-breaking mass is the product of the previous residual factors times the
`k`th break proportion. -/
theorem gemStickBreaking_apply (v : ℕ → ℝ) (k : ℕ) :
    gemStickBreaking v k = (Finset.prod (Finset.range k) fun i ↦ (1 - v i)) * v k := by
  -- The infinite stick-breaking coordinates are defined by this product formula.
  rfl

/-- The canonical `GEM_θ` law, obtained by mapping an i.i.d. `Beta(1, θ)` sequence through the
infinite stick-breaking map. -/
def gemMeasure (θ : ℝ) : Measure (ℕ → ℝ) :=
  Measure.map gemStickBreaking (Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 θ)

-- Proof sketch: unfold `gemMeasure`; by definition it is the pushforward of the i.i.d.
-- `Beta(1, θ)` product law under `gemStickBreaking`.
/-- The `GEM_θ` law is the pushforward of the product `Beta(1, θ)` measure by the infinite
stick-breaking map. -/
theorem gemMeasure_def (θ : ℝ) :
    gemMeasure θ =
      Measure.map gemStickBreaking (Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 θ) := by
  -- This is the defining pushforward formula for `gemMeasure`.
  rfl

/-- The GEM stick-breaking map is continuous for the product topology on real sequences. -/
theorem continuous_gemStickBreaking : Continuous (gemStickBreaking : (ℕ → ℝ) → ℕ → ℝ) := by
  -- prove continuity coordinatewise, then combine the coordinate maps by the
  -- product-topology characterization of continuity into a pi space.
  refine continuous_pi fun k ↦ ?_
  -- the `k`th coordinate is a finite algebraic combination of coordinate
  -- evaluations.
  simpa [gemStickBreaking_apply] using!
    ((continuous_finsetProd _ fun i _ ↦ continuous_const.sub (continuous_apply i)).mul
      (continuous_apply k))

/-- The padded finite stick-breaking sequence is the GEM
stick-breaking map applied to the fixed-space embedded input sequence. -/
theorem paddedFiniteStickBreaking_eq_gemStickBreaking
    (n : ℕ) (v : Fin n → ℝ) :
    paddedFiniteStickBreaking n v =
      gemStickBreaking (padStickBreakingInput n v) := by
  -- normalize the finite predecessor product first, then compare the coordinate
  -- and predecessor factors with the fixed-space embedding one by one.
  funext k
  by_cases hk : k < n + 1
  · simp only [paddedFiniteStickBreaking_apply, hk, gemStickBreaking_apply,
      finiteStickBreaking_apply]
    have hk_le : k ≤ n := by omega
    have hprod :
        (∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j < ⟨k, hk⟩),
            (1 - appendTerminalOne v j)) =
          Finset.prod (Finset.range k) fun i ↦
            (1 - padStickBreakingInput n v i) := by
      -- reindex the predecessor product by the underlying natural value
      -- `j.1 : ℕ`, which bijects the predecessors of `⟨k, hk⟩` with `range k`.
      refine Finset.prod_bij (fun j _ ↦ j.1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj
        exact Finset.mem_range.mpr (by simpa [Fin.lt_def] using hj.2)
      · intro j hj j' hj' hij
        apply Fin.ext
        exact hij
      · intro i hi
        refine ⟨⟨i, Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.le_succ_of_le hk_le)⟩, ?_, rfl⟩
        rw [Finset.mem_filter]
        constructor
        · exact Finset.mem_univ _
        · simpa [Fin.lt_def] using Finset.mem_range.mp hi
      · intro j hj
        rw [Finset.mem_filter] at hj
        change 1 - appendTerminalOne v j =
          1 - padStickBreakingInput n v j.1
        have hjn : j.1 < n := Nat.lt_of_lt_of_le (by simpa [Fin.lt_def] using hj.2) hk_le
        have hcast : j = (⟨j.1, hjn⟩ : Fin n).castSucc := by
          apply Fin.ext
          rfl
        rw [hcast]
        simp only [Fin.val_castSucc]
        rw [padStickBreakingInput_apply_lt (v := v) hjn]
        simp only [appendTerminalOne_def, Fin.lastCases_castSucc]
    have hcoord :
        appendTerminalOne v ⟨k, hk⟩ =
          padStickBreakingInput n v k := by
      by_cases hkn : k < n
      · have hcast : (⟨k, hk⟩ : Fin (n + 1)) = (⟨k, hkn⟩ : Fin n).castSucc := by
          apply Fin.ext
          rfl
        rw [hcast, padStickBreakingInput_apply_lt (v := v) hkn]
        simp only [appendTerminalOne_def, Fin.lastCases_castSucc]
      · have hkeq : k = n := by omega
        subst k
        have hlast : (⟨n, hk⟩ : Fin (n + 1)) = Fin.last n := by
          apply Fin.ext
          rfl
        simpa [hlast, appendTerminalOne_def,
          padStickBreakingInput_apply_eq (v := v)]
    simpa [hprod, hcoord]
  · have hgt : n < k := by omega
    simp only [paddedFiniteStickBreaking_apply, hk, gemStickBreaking_apply,
      padStickBreakingInput_apply_gt (v := v) hgt]
    simp

-- Proof sketch: `gemMeasure θ` is the pushforward of a countable product of `Beta(1, θ)`
-- probability measures, hence it is again a probability measure when `θ > 0`.
/-- The `GEM_θ` law is a probability measure for `θ > 0`. -/
theorem isProbabilityMeasure_gemMeasure (θ : ℝ) (hθ : 0 < θ) :
    IsProbabilityMeasure (gemMeasure θ) := by
  rw [gemMeasure_def]
  let factor : ProbabilityMeasure ℝ := ⟨betaMeasure 1 θ, isProbabilityMeasureBeta zero_lt_one hθ⟩
  exact Measure.isProbabilityMeasure_map
    (μ := Measure.infinitePi fun _ : ℕ ↦ (factor : Measure ℝ))
    measurable_gemStickBreaking.aemeasurable

/-- For `θ > 0`, the one-parameter GEM law bundled as a probability measure. -/
def gemProbabilityMeasure (θ : ℝ) (hθ : 0 < θ) : ProbabilityMeasure (ℕ → ℝ) :=
  ⟨gemMeasure θ, isProbabilityMeasure_gemMeasure θ hθ⟩

-- Proof sketch: unfold `gemProbabilityMeasure`; it is the probability-measure packaging of
-- `gemMeasure θ` using its probability proof.
/-- The underlying measure of `gemProbabilityMeasure θ hθ` is `gemMeasure θ`. -/
theorem gemProbabilityMeasure_toMeasure (θ : ℝ) (hθ : 0 < θ) :
    (gemProbabilityMeasure θ hθ : Measure (ℕ → ℝ)) = gemMeasure θ := by
  -- The coercion from `ProbabilityMeasure` forgets only the bundled proof.
  rfl

/-- For `θ > 0`, the one-parameter GEM law is the two-parameter GEM distribution at
`α = 0`. -/
theorem gemProbabilityMeasure_eq_gemDistribution_zero (θ : ℝ) (hθ : 0 < θ) :
    gemProbabilityMeasure θ hθ =
      gemDistribution 0 θ le_rfl zero_lt_one (by simpa using hθ) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [gemProbabilityMeasure_toMeasure, gemMeasure_def]
  simp [gemDistribution, gemBetaProductLaw, gemBetaCoordinateLaw] <;> rfl

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {Ω' : Type v} [MeasurableSpace Ω']

-- Proof sketch: identify the law of the whole Beta input sequence `(V i)_i` with the infinite
-- product `Beta(1, θ)` measure using independence and the coordinate laws, then compose with the
-- measurable stick-breaking map.
/-- An i.i.d. family of `Beta(1, θ)` random variables has the `GEM_θ` law after applying the
infinite stick-breaking map. -/
theorem hasLaw_gemStickBreaking_of_iid_beta
    (θ : ℝ)
    {P : Measure Ω'} [IsProbabilityMeasure P]
    {V : ℕ → Ω' → ℝ}
    (hV_indep : iIndepFun V P)
    (hV_law : ∀ i : ℕ, HasLaw (V i) (betaMeasure 1 θ) P) :
    HasLaw (fun ω ↦ gemStickBreaking (fun i ↦ V i ω)) (gemMeasure θ) P := by
  have hInput :
      HasLaw (fun ω i ↦ V i ω) (Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 θ) P :=
    hV_indep.hasLaw_infinitePi hV_law (aemeasurable_pi_iff.2 fun i ↦ (hV_law i).aemeasurable)
  have hStick :
      HasLaw gemStickBreaking (gemMeasure θ) (Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 θ) :=
    ⟨measurable_gemStickBreaking.aemeasurable, (gemMeasure_def θ).symm⟩
  exact hStick.comp hInput

-- Proof sketch: first show that the stick-breaking sequence built from the i.i.d. Beta family has
-- law `gemMeasure θ` by identifying the law of the whole input sequence with the product
-- `Beta(1, θ)` measure; then use `HasLaw.identDistrib` to compare it with `Xhat`.
/-- If `X̂` has the limiting `GEM_θ` law and `Z` is the stick-breaking
sequence built from i.i.d. `Beta(1, θ)` variables, then `X̂` and `Z` are identically
distributed; this is the distributional identification `X̂ \overset{\mathcal D}= Z`. -/
theorem identDistrib_gemStickBreaking_of_hasLaw_gemMeasure
    (θ : ℝ)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure Ω'} [IsProbabilityMeasure P]
    {Xhat : Ω → ℕ → ℝ} {V : ℕ → Ω' → ℝ}
    (hXhat : HasLaw Xhat (gemMeasure θ) μ)
    (hV_indep : iIndepFun V P)
    (hV_law : ∀ i : ℕ, HasLaw (V i) (betaMeasure 1 θ) P) :
    IdentDistrib Xhat (fun ω ↦ gemStickBreaking (fun i ↦ V i ω)) μ P := by
  -- Both processes have the same `gemMeasure θ` law, so they are identically distributed.
  exact hXhat.identDistrib (hasLaw_gemStickBreaking_of_iid_beta θ hV_indep hV_law)

end ProbabilityTheory

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import ReasLib.Probability.Expectation
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Arrays of real random variables

A real random-variable array has a finite row at each natural-number index. The row
length may vary with the index. The module defines the measurable sum of each row
and its law under a probability measure.

The predicates on arrays express independence within each row, centering of every
entry, and normalization by requiring the variances in each row to sum to one.
For a null array, the entries are centered and the largest tail probability in a row
tends to zero at each fixed positive threshold.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 15.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ProbabilityTheory

universe u

noncomputable section

variable {Ω : Type u} [MeasurableSpace Ω]

/-- A real random-variable array consists of row lengths `kₙ` together with measurable entries
`Xₙ,ᵢ`, indexed by `i : Fin (kₙ)`. -/
@[expose] def RealRandomVariableArray (Ω : Type u) [MeasurableSpace Ω] : Type u :=
  Σ k : ℕ → ℕ, {X : ∀ n, Fin (k n) → Ω → ℝ // ∀ n i, Measurable (X n i)}

namespace RealRandomVariableArray

/-- Construct an array from its row lengths, entries, and entrywise measurability. -/
@[expose] def mk (rowLength : ℕ → ℕ) (entry : ∀ n, Fin (rowLength n) → Ω → ℝ)
    (measurable_entry : ∀ n i, Measurable (entry n i)) : RealRandomVariableArray Ω :=
  ⟨rowLength, ⟨entry, measurable_entry⟩⟩

/-- The number of entries in each row of an array. -/
@[expose] def rowLength (A : RealRandomVariableArray Ω) : ℕ → ℕ :=
  A.1

/-- The real-valued random variable at a row and entry index. -/
@[expose] def entry (A : RealRandomVariableArray Ω) :
    ∀ n, Fin (A.rowLength n) → Ω → ℝ :=
  A.2.1

/-- Every entry of a real random-variable array is measurable. -/
theorem measurable_entry (A : RealRandomVariableArray Ω) (n : ℕ) (i : Fin (A.rowLength n)) :
    Measurable (A.entry n i) :=
  A.2.2 n i

/-- A real random-variable array can be evaluated at a row index and an entry index. -/
instance instCoeFun :
    CoeFun (RealRandomVariableArray Ω) (fun A ↦ ∀ n, Fin (A.rowLength n) → Ω → ℝ) :=
  ⟨fun A ↦ A.entry⟩

/-- The row sum `Sₙ` of a real random-variable array is the sum of the entries in the `n`-th row. -/
@[expose] def rowSum (A : RealRandomVariableArray Ω) (n : ℕ) : Ω → ℝ :=
  ∑ i : Fin (A.rowLength n), A.entry n i

/-- Evaluating the row sum gives the finite sum of the entries at the sample point. -/
theorem rowSum_apply (A : RealRandomVariableArray Ω) (n : ℕ) (ω : Ω) :
    A.rowSum n ω = ∑ i : Fin (A.rowLength n), A.entry n i ω := by
  simp only [rowSum, Finset.sum_apply]

/-- The row sum of a real random-variable array is measurable because it is a finite sum of
measurable entries. -/
theorem measurable_rowSum (A : RealRandomVariableArray Ω) (n : ℕ) :
    Measurable (A.rowSum n) := by
  have hrow : A.rowSum n = fun ω ↦ ∑ i : Fin (A.rowLength n), A.entry n i ω :=
    funext (A.rowSum_apply n)
  rw [hrow]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ A.measurable_entry n i

/-- The row sum of a real random-variable array is almost everywhere measurable with respect to
any ambient measure. -/
theorem aemeasurable_rowSum (A : RealRandomVariableArray Ω) (μ : Measure Ω) (n : ℕ) :
    AEMeasurable (A.rowSum n) μ :=
  (A.measurable_rowSum n).aemeasurable

/-- The law of the `n`-th row sum of a real random-variable array. -/
noncomputable abbrev rowSumLaw
    (A : RealRandomVariableArray Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    ProbabilityMeasure ℝ :=
  ProbabilityMeasure.mapAEMeasurable ⟨μ, inferInstance⟩ (A.aemeasurable_rowSum μ n)

/-- The row-sum law is the pushforward of the underlying probability measure along the row sum. -/
theorem rowSumLaw_toMeasure
    (A : RealRandomVariableArray Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    (A.rowSumLaw μ n : Measure ℝ) = Measure.map (A.rowSum n) μ := by
  exact rfl

/-- A real random-variable array is independent if every row is an independent finite family. -/
class IsIndependent (A : RealRandomVariableArray Ω) (μ : Measure Ω) : Prop where
  rowwise : ∀ n, iIndepFun (A.entry n) μ

/-- A real random-variable array is centered if each entry is integrable and has expectation zero. -/
class IsCentered (A : RealRandomVariableArray Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] : Prop
    where
  centered : ∀ n i, _root_.IsCentered (A.entry n i) μ

/-- In a centered array, each entry is integrable. -/
theorem IsCentered.integrable
    {A : RealRandomVariableArray Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] [hA : IsCentered A μ]
    (n : ℕ) (i : Fin (A.rowLength n)) :
    Integrable (A.entry n i) μ :=
  (hA.centered n i).1

/-- In a centered array, each entry has expectation zero. -/
theorem IsCentered.expectation_eq_zero
    {A : RealRandomVariableArray Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] [hA : IsCentered A μ]
    (n : ℕ) (i : Fin (A.rowLength n)) :
    μ[A.entry n i] = 0 :=
  (hA.centered n i).2

/-- A real random-variable array is normed if every entry is square-integrable and the sum of the
row variances is `1` in each row. -/
class IsNormed (A : RealRandomVariableArray Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] : Prop
    where
  memLp_two : ∀ n i, MemLp (A.entry n i) 2 μ
  variance_sum_eq_one : ∀ n, ∑ i : Fin (A.rowLength n), Var[A.entry n i; μ] = 1

/-- A real random-variable array is a null array if it is centered and the largest tail
probability in each row tends to `0` for every fixed threshold `ε > 0`. -/
class IsNull (A : RealRandomVariableArray Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] : Prop
    extends IsCentered A μ where
  asymptotically_negligible :
    ∀ ⦃ε : ℝ⦄, 0 < ε →
      Filter.Tendsto
        (fun n ↦ ⨆ i : Fin (A.rowLength n), μ {ω | ε < |A.entry n i ω|})
        Filter.atTop (nhds 0)

end RealRandomVariableArray

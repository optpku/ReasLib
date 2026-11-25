module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Basic
public import ReasLib.Algebra.Order.Ring.Abs
public import ReasLib.Analysis.Distribution.DivergencePairing

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

/-- The distributional total variation of `f ∈ L¹(Ω)` is the extended-real
supremum of the signed integral divergence pairing
`∫ x, f x * admissibleDivergence v x ∂domainMeasure Ω` over ambient `C¹`
vector fields `v` with compact support contained in `Ω` and `‖v x‖ ≤ 1`
for every `x ∈ Ω`. -/
@[expose]
def totalVariation
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) : EReal :=
  sSup (Set.range fun v : AdmissibleTestField Ω ↦
    (admissibleDivergencePairing f v : EReal))

/-- The total variation of `f ∈ L¹(Ω)` equals the extended-real supremum
of its admissible divergence pairings. -/
theorem totalVariation_def
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    totalVariation f =
      sSup (Set.range fun v : AdmissibleTestField Ω ↦
        (admissibleDivergencePairing f v : EReal)) := by
  -- Unfold the definition to expose the defining supremum.
  simp [totalVariation]

/-- Every admissible divergence pairing is bounded above by `totalVariation`. -/
theorem admissibleDivergencePairing_le_totalVariation
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (v : AdmissibleTestField Ω) :
    (admissibleDivergencePairing f v : EReal) ≤ totalVariation f := by
  rw [totalVariation_def]
  exact le_sSup ⟨v, rfl⟩

/-- An `EReal` upper bound for every admissible divergence pairing bounds
`totalVariation`. -/
theorem totalVariation_le_of_forall_admissibleDivergencePairing_le
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    {a : EReal}
    (ha : ∀ v : AdmissibleTestField Ω, (admissibleDivergencePairing f v : EReal) ≤ a) :
    totalVariation f ≤ a := by
  rw [totalVariation_def]
  refine sSup_le ?_
  rintro _ ⟨v, rfl⟩
  exact ha v

/-- A total-variation value is identified once every admissible divergence pairing is bounded
above by `a` and one admissible test field attains `a`. -/
theorem totalVariation_eq_of_pairing_upper_bound_and_attained
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    {a : EReal}
    (hupper :
      ∀ v : AdmissibleTestField Ω, (admissibleDivergencePairing f v : EReal) ≤ a)
    (v : AdmissibleTestField Ω)
    (hsharp : (admissibleDivergencePairing f v : EReal) = a) :
    totalVariation f = a := by
  apply le_antisymm
  · exact totalVariation_le_of_forall_admissibleDivergencePairing_le f hupper
  · rw [← hsharp]
    exact admissibleDivergencePairing_le_totalVariation f v

/-- The distributional total variation of `f` is the absolute difference of `f0` and `f1`
if every admissible divergence pairing is `(f0 - f1) * midpointValue v`, each
`midpointValue v` has absolute value at most one, and an admissible field attains
`Real.sign (f0 - f1)` under `midpointValue`. -/
theorem totalVariation_eq_abs_sub_of_pairing_eq_sub_mul
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (f0 f1 : ℝ)
    (midpointValue : AdmissibleTestField Ω → ℝ)
    (hpairing :
      ∀ v : AdmissibleTestField Ω,
        admissibleDivergencePairing f v = (f0 - f1) * midpointValue v)
    (hmidpoint_le_one : ∀ v : AdmissibleTestField Ω, |midpointValue v| ≤ 1)
    (v : AdmissibleTestField Ω)
    (hmidpoint_sign : midpointValue v = Real.sign (f0 - f1)) :
    totalVariation f = (↑(|f1 - f0|) : EReal) := by
  refine totalVariation_eq_of_pairing_upper_bound_and_attained f ?_ v ?_
  · intro w
    rw [hpairing w]
    exact EReal.coe_le_coe_iff.mpr
      (Real.sub_mul_le_abs_sub_of_abs_le_one f0 f1 (midpointValue w) (hmidpoint_le_one w))
  · rw [hpairing v, hmidpoint_sign, Real.sub_mul_sign_eq_abs_sub]

/-- A set of `L¹(Ω)` functions is BV-bounded if a single real constant bounds
the sum of the `L¹(Ω)` norm and the distributional total variation of every
function in the set. -/
@[expose]
def IsBVBounded
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (S : Set (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))) : Prop :=
  ∃ C : ℝ, ∀ ⦃f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)⦄, f ∈ S →
    ((‖f‖ : ℝ) : EReal) + totalVariation f ≤ (C : EReal)

/-- The defining BV-bound inequality for a BV-bounded set. -/
theorem IsBVBounded.norm_add_totalVariation_le
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {S : Set (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))}
    (hS : IsBVBounded S) :
    ∃ C : ℝ, ∀ ⦃f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)⦄, f ∈ S →
      ((‖f‖ : ℝ) : EReal) + totalVariation f ≤ (C : EReal) :=
  hS

/-- A subset of a BV-bounded set is BV-bounded. -/
theorem IsBVBounded.mono
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {S T : Set (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))}
    (hT : IsBVBounded T)
    (hST : S ⊆ T) :
    IsBVBounded S := by
  rcases hT with ⟨C, hC⟩
  exact ⟨C, fun {_f} hfS ↦ hC (hST hfS)⟩

/-- The nonsmooth dual approximation to total variation on `L¹(Ω)` with dual
penalty `φStar` is the extended-real supremum over admissible test fields of
the real integral of the negative divergence pairing integrand minus the penalty. -/
@[expose]
def approximateTotalVariation
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (φStar : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) : EReal :=
  sSup (Set.range fun v : AdmissibleTestField Ω ↦
    (((∫ x, (-(f x)) * admissibleDivergence v x - φStar (v.toTestFunction x)
          ∂domainMeasure Ω) : ℝ) : EReal))

/-- The dual approximation `approximateTotalVariation φStar f` equals the
extended-real supremum of the penalized divergence integrals. -/
theorem approximateTotalVariation_def
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (φStar : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    approximateTotalVariation φStar f =
      sSup (Set.range fun v : AdmissibleTestField Ω ↦
        (((∫ x, (-(f x)) * admissibleDivergence v x - φStar (v.toTestFunction x)
              ∂domainMeasure Ω) : ℝ) : EReal)) := rfl

/-- The smooth-norm approximation to total variation uses the square-root dual
penalty `y ↦ (-β) * Real.sqrt (1 - ‖y‖ ^ 2)`. -/
@[expose]
def smoothNormApproxTotalVariation
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (β : ℝ)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) : EReal :=
  approximateTotalVariation
    (fun y ↦ (-β) * Real.sqrt (1 - ‖y‖ ^ 2)) f

namespace Approximation

/-- Scoped notation for the smooth-norm approximation to total variation. -/
scoped notation "J_β" => smoothNormApproxTotalVariation

end Approximation

open scoped VariationalRegularization.Approximation

/-- The smooth-norm approximation is the supremum of the admissible-field
integrals with the square-root term added to the negative divergence pairing integrand. -/
theorem smoothNormApproxTotalVariation_def
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (β : ℝ)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    J_β β f =
      sSup (Set.range fun v : AdmissibleTestField Ω ↦
        (((∫ x, (-(f x)) * admissibleDivergence v x +
                β * Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2)
              ∂domainMeasure Ω) : ℝ) : EReal)) := by
  simp only [smoothNormApproxTotalVariation, approximateTotalVariation, sub_eq_add_neg,
    neg_mul, neg_neg]

/-- The smooth-norm approximation is the dual approximation with the square-root penalty. -/
theorem smoothNormApproxTotalVariation_eq_approximateTotalVariation
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (β : ℝ)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    J_β β f =
      approximateTotalVariation
        (fun y ↦ (-β) * Real.sqrt (1 - ‖y‖ ^ 2)) f := rfl

/-- The Huber approximation to total variation uses the quadratic dual penalty `y ↦ (ε / 2) * ‖y‖ ^ 2`. -/
@[expose]
def huberApproxTotalVariation
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (ε : ℝ)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) : EReal :=
  approximateTotalVariation
    (fun y ↦ (ε / 2) * ‖y‖ ^ 2) f

namespace Approximation

/-- Scoped notation for the Huber approximation to total variation. -/
scoped notation "J_ε" => huberApproxTotalVariation

end Approximation

/-- The Huber approximation is the supremum of the admissible-field integrals
with the quadratic penalty subtracted from the negative divergence pairing integrand. -/
theorem huberApproxTotalVariation_def
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (ε : ℝ)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    J_ε ε f =
      sSup (Set.range fun v : AdmissibleTestField Ω ↦
        (((∫ x, (-(f x)) * admissibleDivergence v x -
                (ε / 2) * ‖v.toTestFunction x‖ ^ 2
              ∂domainMeasure Ω) : ℝ) : EReal)) := rfl

/-- The Huber approximation is the dual approximation with the quadratic penalty. -/
theorem huberApproxTotalVariation_eq_approximateTotalVariation
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (ε : ℝ)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    J_ε ε f =
      approximateTotalVariation
        (fun y ↦ (ε / 2) * ‖y‖ ^ 2) f := rfl

/-- The total variation is nonnegative. -/
lemma totalVariation_nonneg
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    (0 : EReal) ≤ totalVariation f := by
  -- The zero admissible field contributes the value `0` to the defining supremum.
  rw [totalVariation_def]
  refine le_sSup ?_
  refine ⟨AdmissibleTestField.zero Ω, by
    simp [admissibleDivergencePairing_def, AdmissibleTestField.divergence_zero]⟩

/-- The Huber approximation to total variation is nonnegative for every real parameter. -/
lemma huberApproxTotalVariation_nonneg
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (ε : ℝ)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    (0 : EReal) ≤ J_ε ε f := by
  -- The zero admissible field contributes the value `0` to the defining supremum of `J_ε`.
  rw [huberApproxTotalVariation_def]
  refine le_sSup ?_
  refine ⟨AdmissibleTestField.zero Ω, ?_⟩
  simp [AdmissibleTestField.zero_toTestFunction, AdmissibleTestField.divergence_zero]

end VariationalRegularization

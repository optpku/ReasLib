/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Order.LiminfLimsup
public import ReasLib.Algebra.Order.Ring.Abs
public import ReasLib.Analysis.Distribution.DivergencePairing

/-!
# Distributional total variation on `L¹`

Total variation is the extended-real supremum of the divergence pairings
with compactly supported `C¹` vector fields bounded in norm by one.
It is lower semicontinuous for strong `L¹` convergence, subadditive, and
invariant under negation. The module also defines BV-bounded sets and
penalized versions of the supremum, including the smooth-norm and Huber
approximations.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 8.
-/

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

/-- On `L¹(Ω)`, total variation is the pointwise extended-real supremum of the continuous
linear functionals given by signed divergence pairings with admissible test fields. -/
theorem totalVariation_eq_iSup
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} :
    (fun f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) ↦ totalVariation f) =
      fun f ↦ ⨆ v : AdmissibleTestField Ω, (admissibleDivergencePairingL1CLM v f : EReal) := by
  -- Expand the defining supremum and evaluate each continuous linear pairing.
  funext f
  rw [totalVariation_def, sSup_range]
  simp [admissibleDivergencePairingL1CLM_apply]

/-- Extended-real total variation is lower semicontinuous for the strong `L¹(Ω)` topology. -/
theorem totalVariation_lowerSemicontinuous
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} :
    LowerSemicontinuous (fun f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) ↦ totalVariation f) := by
  -- Lower semicontinuity is preserved by the supremum of the fixed-field pairings.
  rw [totalVariation_eq_iSup]
  exact lowerSemicontinuous_iSup fun v ↦ admissibleDivergencePairingL1CLM_lowerSemicontinuous v

/-- If a sequence converges strongly in `L¹(Ω)`, the total variation of the limit is at most
the liminf of the total variations of its terms. -/
theorem lpTotalVariation_le_liminf_of_tendstoL1
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {u : ℕ → MeasureTheory.Lp ℝ 1 (domainMeasure Ω)}
    {g : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)}
    (hu : Filter.Tendsto u Filter.atTop (nhds g)) :
    totalVariation g ≤ Filter.liminf (fun n ↦ totalVariation (u n)) Filter.atTop := by
  let Φ : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) → EReal := fun f ↦ totalVariation f
  -- Lower semicontinuity controls the neighborhood liminf at the strong limit point.
  have hsc :
      Φ g ≤ Filter.liminf Φ (nhds g) :=
    (totalVariation_lowerSemicontinuous (Ω := Ω)).le_liminf g
  -- The sequence liminf dominates the neighborhood liminf along the convergent trajectory.
  have hcomp :
      Filter.liminf Φ (nhds g) ≤ Filter.liminf (fun n ↦ Φ (u n)) Filter.atTop :=
    hu.liminf_le_liminf_comp
  simpa [Φ] using le_trans hsc hcomp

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

/-- The raw total variation of the zero function is zero. -/
theorem totalVariation_zero
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} :
    VariationalRegularization.totalVariation (0 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) = 0 := by
  -- Bound the supremum above by `0`, then combine with nonnegativity.
  apply le_antisymm
  · refine totalVariation_le_of_forall_admissibleDivergencePairing_le (0 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) ?_
    intro v
    have hpair : admissibleDivergencePairing (0 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) v = 0 := by
      rw [admissibleDivergencePairing_def]
      calc
        ∫ x, ((0 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) x) * admissibleDivergence v x ∂domainMeasure Ω
            = ∫ x, (0 : ℝ) ∂domainMeasure Ω := by
                refine MeasureTheory.integral_congr_ae ?_
                filter_upwards
                  [MeasureTheory.Lp.coeFn_zero (E := ℝ) (p := (1 : ENNReal))
                    (μ := domainMeasure Ω)] with x hx
                rw [hx, Pi.zero_apply]
                simp
        _ = 0 := by simp
    simp [hpair]
  · exact totalVariation_nonneg (0 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))

/-- The raw total variation is subadditive on `L¹(Ω)`. -/
theorem totalVariation_add_le
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f g : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    VariationalRegularization.totalVariation (f + g) ≤
      VariationalRegularization.totalVariation f + VariationalRegularization.totalVariation g := by
  -- Compare each admissible pairing with the sum of its two raw total-variation bounds.
  refine totalVariation_le_of_forall_admissibleDivergencePairing_le (f + g) ?_
  intro v
  calc
    (admissibleDivergencePairing (f + g) v : EReal)
        = (admissibleDivergencePairing f v : EReal) +
            (admissibleDivergencePairing g v : EReal) := by
              rw [← admissibleDivergencePairingL1CLM_apply (Ω := Ω) v (f + g), map_add,
                admissibleDivergencePairingL1CLM_apply, admissibleDivergencePairingL1CLM_apply,
                EReal.coe_add]
    _ ≤ VariationalRegularization.totalVariation f + VariationalRegularization.totalVariation g :=
      add_le_add
        (admissibleDivergencePairing_le_totalVariation f v)
        (admissibleDivergencePairing_le_totalVariation g v)

/-- The raw total variation is invariant under negation. -/
theorem totalVariation_neg
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    VariationalRegularization.totalVariation (-f) = VariationalRegularization.totalVariation f := by
  apply le_antisymm
  · refine totalVariation_le_of_forall_admissibleDivergencePairing_le (-f) ?_
    intro v
    rw [admissibleDivergencePairing_neg_left]
    exact admissibleDivergencePairing_le_totalVariation f v.negate
  · refine totalVariation_le_of_forall_admissibleDivergencePairing_le f ?_
    intro v
    calc
      (admissibleDivergencePairing f v : EReal) =
          (admissibleDivergencePairing (-f) v.negate : EReal) := by
        rw [← admissibleDivergencePairing_neg_left (-f) v, neg_neg]
      _ ≤ totalVariation (-f) :=
        admissibleDivergencePairing_le_totalVariation (-f) v.negate

/-- Real scaling increases the raw total variation by at most
the scalar norm. -/
theorem totalVariation_smul_le
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (a : ℝ)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    VariationalRegularization.totalVariation (a • f) ≤
      (((‖a‖ : ℝ) : EReal) * VariationalRegularization.totalVariation f) := by
  by_cases ha_zero : a = 0
  · -- The zero scalar collapses the raw total variation to zero.
    subst ha_zero
    simp [totalVariation_zero]
  by_cases ha_nonneg : 0 ≤ a
  · -- In the nonnegative case, factor the scalar directly through the pairing CLM.
    refine totalVariation_le_of_forall_admissibleDivergencePairing_le (a • f) ?_
    intro v
    calc
      (admissibleDivergencePairing (a • f) v : EReal)
          = (a : EReal) * (admissibleDivergencePairing f v : EReal) := by
              rw [← admissibleDivergencePairingL1CLM_apply (Ω := Ω) v (a • f), map_smul,
                admissibleDivergencePairingL1CLM_apply, smul_eq_mul, EReal.coe_mul]
      _ ≤ (a : EReal) * VariationalRegularization.totalVariation f := by
            exact mul_le_mul_of_nonneg_left
              (admissibleDivergencePairing_le_totalVariation f v) (by exact_mod_cast ha_nonneg)
      _ = (((‖a‖ : ℝ) : EReal) * VariationalRegularization.totalVariation f) := by
            simp [Real.norm_of_nonneg ha_nonneg]
  · -- For negative scalars, move the sign into the admissible field and reuse the positive case.
    have ha_lt : a < 0 := lt_of_not_ge ha_nonneg
    refine totalVariation_le_of_forall_admissibleDivergencePairing_le (a • f) ?_
    intro v
    calc
      (admissibleDivergencePairing (a • f) v : EReal)
          = ((-a : ℝ) : EReal) * (admissibleDivergencePairing f v.negate : EReal) := by
              rw [show a • f = (-a) • (-f) by simp]
              rw [← admissibleDivergencePairingL1CLM_apply (Ω := Ω) v ((-a) • (-f)), map_smul,
                admissibleDivergencePairingL1CLM_apply, smul_eq_mul, EReal.coe_mul,
                admissibleDivergencePairing_neg_left]
      _ ≤ ((-a : ℝ) : EReal) * VariationalRegularization.totalVariation f := by
            exact mul_le_mul_of_nonneg_left
              (admissibleDivergencePairing_le_totalVariation f v.negate)
              (by exact_mod_cast le_of_lt (neg_pos.mpr ha_lt))
      _ = (((‖a‖ : ℝ) : EReal) * VariationalRegularization.totalVariation f) := by
            simp [Real.norm_of_nonpos (le_of_lt ha_lt)]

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

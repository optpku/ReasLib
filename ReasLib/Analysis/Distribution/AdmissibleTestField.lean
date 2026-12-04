/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Admissible test fields and their divergence

An admissible test field on a Euclidean open set is a continuously
differentiable vector field with compact support contained in the open set
and pointwise norm at most one there. Its divergence is the sum of the
diagonal entries of its Fréchet derivative. The zero field and the negative
of any admissible field are admissible, and divergence respects zero and
negation.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

/-- A compactly supported `C¹` vector field on `Ω` with pointwise norm at most `1` on `Ω`. -/
structure AdmissibleTestField (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) where
  /-- The underlying compactly supported `C¹` vector field on `Ω`. -/
  toTestFunction : TestFunction Ω (EuclideanSpace ℝ (Fin d)) 1
  /-- The pointwise norm bound on `Ω`. -/
  norm_le_one :
    ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖toTestFunction x‖ ≤ 1

/-- The pointwise unit norm bound is preserved by negating the underlying test function. -/
private lemma admissibleTestField_negNormLeOne
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω) :
    ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖(-v.toTestFunction) x‖ ≤ 1 := by
  -- Negation does not change the pointwise norm of the test field.
  intro x hx
  simpa using v.norm_le_one x hx

namespace AdmissibleTestField

/-- Package a test function whose norm is at most `1` at each point of `Ω`. -/
@[expose]
def ofTestFunction
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : TestFunction Ω (EuclideanSpace ℝ (Fin d)) 1)
    (h_norm : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖v x‖ ≤ 1) :
    AdmissibleTestField Ω :=
  { toTestFunction := v
    norm_le_one := h_norm }

/-- `ofTestFunction` recovers the supplied bundled test function. -/
theorem ofTestFunction_toTestFunction
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : TestFunction Ω (EuclideanSpace ℝ (Fin d)) 1)
    (h_norm : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖v x‖ ≤ 1) :
    (ofTestFunction v h_norm).toTestFunction = v := rfl

/-- The underlying vector field is ambient `C¹`, has compact support with topological support
contained in `Ω`, and has pointwise norm at most `1` on `Ω`. -/
theorem spec
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω) :
    ContDiff ℝ 1 v.toTestFunction ∧
      HasCompactSupport v.toTestFunction ∧
      tsupport v.toTestFunction ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖v.toTestFunction x‖ ≤ 1) := by
  exact ⟨v.toTestFunction.contDiff, v.toTestFunction.hasCompactSupport,
    v.toTestFunction.tsupport_subset, v.norm_le_one⟩

/-- The zero test field satisfies the admissibility norm bound. -/
theorem zero_norm_le_one
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} :
    ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖(0 : TestFunction Ω (EuclideanSpace ℝ (Fin d)) 1) x‖ ≤ 1 := by
  intro x _
  simp

/-- The zero compactly supported `C¹` vector field is admissible. -/
@[expose]
def zero
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    AdmissibleTestField Ω :=
  { toTestFunction := 0
    norm_le_one := zero_norm_le_one }

/-- The underlying test function of `zero` is `0`. -/
theorem zero_toTestFunction
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    (zero Ω).toTestFunction = 0 := rfl

/-- The pointwise negative of an admissible test field is an admissible test field. -/
def negate
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω) :
    AdmissibleTestField Ω :=
  ofTestFunction (-v.toTestFunction) (admissibleTestField_negNormLeOne v)

/-- The underlying test function of `v.negate` is `-v.toTestFunction`. -/
@[simp] theorem negate_toTestFunction
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω) :
    v.negate.toTestFunction = -v.toTestFunction := by
  -- The constructor `ofTestFunction` records the supplied negated test function verbatim.
  exact AdmissibleTestField.ofTestFunction_toTestFunction
    (-v.toTestFunction) (admissibleTestField_negNormLeOne v)

end AdmissibleTestField

open scoped BigOperators

/-- The coordinate divergence of an admissible test field on `Ω`. -/
@[expose]
def admissibleDivergence
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ v.toTestFunction x (EuclideanSpace.single i (1 : ℝ)) i

/-- The defining coordinate formula for `admissibleDivergence`. -/
theorem admissibleDivergence_def
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω) (x : EuclideanSpace ℝ (Fin d)) :
    admissibleDivergence v x =
      ∑ i : Fin d, fderiv ℝ v.toTestFunction x (EuclideanSpace.single i (1 : ℝ)) i := rfl

/-- Negating an admissible field negates its divergence. -/
@[simp] lemma admissibleDivergence_negate
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    admissibleDivergence v.negate x = -admissibleDivergence v x := by
  -- Rewrite the derivative of the negated test field once, then simplify the coordinate sum.
  have hneg : fderiv ℝ (⇑(-v.toTestFunction)) x = -fderiv ℝ v.toTestFunction x := by
    change fderiv ℝ (fun y => -v.toTestFunction y) x = -fderiv ℝ v.toTestFunction x
    simp
  rw [admissibleDivergence_def, admissibleDivergence_def, AdmissibleTestField.negate_toTestFunction]
  rw [hneg]
  simp

/-- The zero admissible field gives zero divergence. -/
@[simp] lemma AdmissibleTestField.divergence_zero
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (x : EuclideanSpace ℝ (Fin d)) :
    admissibleDivergence (AdmissibleTestField.zero Ω) x = 0 := by
  -- Rewrite the derivative of the zero test field and simplify the coordinate sum.
  have hzero :
      fderiv ℝ (⇑(0 : TestFunction Ω (EuclideanSpace ℝ (Fin d)) 1)) x = 0 := by
    change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) => (0 : EuclideanSpace ℝ (Fin d))) x = 0
    simp
  rw [admissibleDivergence_def, AdmissibleTestField.zero_toTestFunction, hzero]
  simp

end VariationalRegularization

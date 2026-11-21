module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2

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

end VariationalRegularization

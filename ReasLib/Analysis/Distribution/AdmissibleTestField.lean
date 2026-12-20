/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang, ReasBook Team
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Admissible test fields

An admissible test field on a Euclidean open set is a continuously
differentiable vector field with compact support contained in the open set
and pointwise norm at most one there. The zero field and the pointwise
negative of any admissible field are admissible.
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

/-- Package an ambient `C¹` vector field whose topological support is compact and
contained in `Ω` and whose norm is at most `1` on `Ω`. -/
@[expose]
def ofContDiff
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hψ_cont : ContDiff ℝ 1 ψ)
    (hψ_compact : HasCompactSupport ψ)
    (hψ_subset : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hψ_norm : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖ψ x‖ ≤ 1) :
    AdmissibleTestField Ω :=
  ofTestFunction (TestFunction.mk ψ hψ_cont hψ_compact hψ_subset) hψ_norm

/-- Evaluating the test function packaged by `ofContDiff` recovers the ambient field. -/
theorem ofContDiff_apply
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hψ_cont : ContDiff ℝ 1 ψ)
    (hψ_compact : HasCompactSupport ψ)
    (hψ_subset : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hψ_norm : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖ψ x‖ ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    (ofContDiff ψ hψ_cont hψ_compact hψ_subset hψ_norm).toTestFunction x = ψ x := rfl

/-- An ambient `C¹` compactly supported field inside `Ω`
with pointwise norm at most `1` packages as an admissible test field. -/
theorem exists_of_contDiff
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hψ_cont : ContDiff ℝ 1 ψ)
    (hψ_compact : HasCompactSupport ψ)
    (hψ_subset : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hψ_norm : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖ψ x‖ ≤ 1) :
    ∃ v : AdmissibleTestField Ω, ∀ x, v.toTestFunction x = ψ x := by
  exact ⟨ofContDiff ψ hψ_cont hψ_compact hψ_subset hψ_norm,
    ofContDiff_apply ψ hψ_cont hψ_compact hψ_subset hψ_norm⟩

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

/-- Translation by `a` preserves admissibility of test fields on the whole Euclidean space. -/
@[expose] def translate
    (v : AdmissibleTestField (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))
    (a : EuclideanSpace ℝ (Fin d)) :
    AdmissibleTestField (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) where
  toTestFunction := TestFunction.mk (fun x ↦ v.toTestFunction (x + a))
    (v.toTestFunction.contDiff.comp (contDiff_id.add contDiff_const))
    (v.toTestFunction.hasCompactSupport.comp_homeomorph (Homeomorph.addRight a))
    (Set.subset_univ _)
  norm_le_one x _ := v.norm_le_one (x + a) (Set.mem_univ _)

/-- The translated test field at `x` is the original field at `x + a`. -/
@[simp] lemma translate_apply
    (v : AdmissibleTestField (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))
    (a x : EuclideanSpace ℝ (Fin d)) :
    (translate v a).toTestFunction x = v.toTestFunction (x + a) := rfl

end AdmissibleTestField

end VariationalRegularization

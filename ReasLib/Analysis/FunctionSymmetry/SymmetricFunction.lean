/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Action
public import ReasLib.Analysis.Convex.ProperFunction

/-!
# Symmetric functions under orthogonal actions

`IsSymmetricFunction` expresses that a proper extended-real-valued function on
a finite real coordinate space is invariant under each matrix in a specified
family of orthogonal matrices. The module gives the equivalent formulation in
terms of properness and pointwise invariance, and shows that the constant zero
function is symmetric for every such family.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 7.
-/

@[expose] public section

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- A proper extended-real-valued function is symmetric with respect to a family of orthogonal
matrices if every matrix in the family preserves its values. -/
class IsSymmetricFunction (𝒜 : Set (Matrix.orthogonalGroup ι ℝ))
    (f : (ι → ℝ) → EReal) : Prop extends IsProperExtendedRealFunction f where
  map_smul (A : Matrix.orthogonalGroup ι ℝ) (hA : A ∈ 𝒜) (x : ι → ℝ) :
    f (A • x) = f x

/-- The constant zero extended-real-valued function is symmetric with respect to any family of
orthogonal matrices. -/
instance IsSymmetricFunction.zero_instance (𝒜 : Set (Matrix.orthogonalGroup ι ℝ)) :
    IsSymmetricFunction 𝒜 (fun _ : ι → ℝ ↦ (0 : EReal)) := by
  refine
    { toIsProperExtendedRealFunction := ?_
      map_smul := ?_ }
  · refine
      { ne_bot := ?_
        effective_domain_nonempty := ?_ }
    · -- The constant zero function never attains `-∞`, so the first properness field is immediate.
      intro x
      simp
    · -- The zero vector lies in the effective domain because the function value there is finite.
      refine ⟨0, ?_⟩
      simp [effective_domain]
  · -- Symmetry follows because the function is constant, so both sides reduce to the same value.
    intro A hA x
    simp

/-- A function is symmetric with respect to a family of orthogonal matrices exactly when it is
proper and invariant under every matrix in the family. -/
theorem isSymmetricFunction_iff (𝒜 : Set (Matrix.orthogonalGroup ι ℝ))
    (f : (ι → ℝ) → EReal) :
    IsSymmetricFunction 𝒜 f ↔ IsProperExtendedRealFunction f ∧
      ∀ A : Matrix.orthogonalGroup ι ℝ, A ∈ 𝒜 → ∀ x : ι → ℝ, f (A • x) = f x := by
  constructor
  · intro hf
    exact ⟨hf.toIsProperExtendedRealFunction, hf.map_smul⟩
  · rintro ⟨hproper, hsmul⟩
    exact { toIsProperExtendedRealFunction := hproper, map_smul := hsmul }

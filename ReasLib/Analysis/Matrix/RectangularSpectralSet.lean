/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.SpectralFunction
public import ReasLib.Analysis.Matrix.SingularValueConvexity
public import ReasLib.Analysis.Convex.ExtendedIndicator
import ReasLib.Analysis.Convex.Distance

/-!
# Spectral sets of rectangular matrices

A rectangular spectral set is the preimage of a set of profiles under
the ordered singular-value map. A closed convex profile set whose
indicator is invariant under sign changes and permutations gives a
convex matrix preimage. Symmetric spectral sets are characterized by
factoring their extended indicators through a proper, absolutely
permutation-symmetric profile indicator.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 7.
-/

@[expose] public section

namespace Matrix

variable {m n : ℕ}

/-- The rectangular spectral set associated with `C` consists of the real `m × n` matrices whose
ordered singular-value vector lies in `C`. -/
noncomputable def rectangularSpectralSet (C : Set (Fin (min m n) → ℝ)) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  singular_value_function ⁻¹' C

/-- The rectangular spectral set is the preimage of `C` under `singular_value_function`. -/
theorem rectangularSpectralSet_eq_preimage (C : Set (Fin (min m n) → ℝ)) :
    rectangularSpectralSet (m := m) (n := n) C = singular_value_function ⁻¹' C := by
  rfl

-- Proof sketch: unfold `rectangularSpectralSet`; membership is exactly the condition that the
-- ordered singular-value vector of `Y` lies in `C`.
/-- A matrix belongs to `rectangularSpectralSet C` exactly when its ordered singular-value vector
lies in `C`. -/
theorem mem_rectangularSpectralSet_iff {C : Set (Fin (min m n) → ℝ)} {Y : Matrix (Fin m) (Fin n) ℝ} :
    Y ∈ rectangularSpectralSet C ↔ singular_value_function Y ∈ C := by
  rfl

/-- A closed convex profile set with absolutely permutation-symmetric indicator has a convex
rectangular spectral set. -/
theorem convex_rectangularSpectralSet
    (C : Set (Fin (min m n) → ℝ))
    (hC_abs : Function.IsAbsolutelyPermutationSymmetric (extendedIndicator C))
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) :
    Convex ℝ (rectangularSpectralSet (m := m) (n := n) C) := by
  have hlift_closed_convex :
      LowerSemicontinuous (extendedIndicator C ∘ singular_value_function (m := m) (n := n)) ∧
        is_convex_function (extendedIndicator C ∘ singular_value_function) :=
    absolutely_symmetric_spectral_closed_convex_forward (extendedIndicator C) hC_abs
      ((extendedIndicator_lowerSemicontinuous_iff_isClosed C).2 hC_closed)
      (extendedIndicator_isConvexFunction_of_convex C hC_convex)
  have hdom_eq :
      effective_domain (extendedIndicator C ∘ singular_value_function) =
        rectangularSpectralSet (m := m) (n := n) C := by
    ext Y
    rw [mem_effective_domain_comp_iff, mem_effective_domain_extendedIndicator,
      mem_rectangularSpectralSet_iff]
  rw [← hdom_eq]
  exact effective_domain_convex_of_is_convex_function hlift_closed_convex.2

/-- A set `C ⊆ ℝ^(min(m,n))` is associated to a set `T ⊆ ℝ^(m × n)` when the extended indicator
of `T` is the extended indicator of `C` composed with the ordered singular-value map, and the
extended indicator of `C` is proper and absolutely permutation symmetric. -/
def IsAssociatedSymmetricSpectralSet
    (T : Set (Matrix (Fin m) (Fin n) ℝ)) (C : Set (Fin (min m n) → ℝ)) : Prop :=
  Function.IsAbsolutelyPermutationSymmetric (extendedIndicator C) ∧
    extendedIndicator T = extendedIndicator C ∘ singular_value_function

/-- A set `T ⊆ ℝ^(m × n)` is symmetric spectral when its extended indicator factors through the
ordered singular-value map via a proper, absolutely permutation-symmetric extended indicator
of an associated profile set. -/
def IsSymmetricSpectralSet (T : Set (Matrix (Fin m) (Fin n) ℝ)) : Prop :=
  ∃ C : Set (Fin (min m n) → ℝ), IsAssociatedSymmetricSpectralSet T C

/-- A set of real `m × n` matrices is symmetric spectral exactly when it admits an associated set
in singular-value coordinates. -/
theorem isSymmetricSpectralSet_iff_exists_associatedSet
    (T : Set (Matrix (Fin m) (Fin n) ℝ)) :
    IsSymmetricSpectralSet T ↔
      ∃ C : Set (Fin (min m n) → ℝ), IsAssociatedSymmetricSpectralSet T C := by
  rfl

/-- The extended indicator of an associated profile set supplies an absolutely permutation
symmetric singular-value factorization of the extended indicator of the matrix set. -/
theorem associated_set_factorization_of_extendedIndicator
    {T : Set (Matrix (Fin m) (Fin n) ℝ)} {C : Set (Fin (min m n) → ℝ)}
    (hTC : IsAssociatedSymmetricSpectralSet T C) :
    HasAbsolutelyPermutationSymmetricSingularValueFactorization (extendedIndicator T) := by
  rcases hTC with ⟨hC_abs, hcomp⟩
  exact
    HasAbsolutelyPermutationSymmetricSingularValueFactorization.mk
      (extendedIndicator C)
      hC_abs
      hcomp

/-- The extended indicator of a symmetric spectral set is a symmetric spectral function on real
`m × n` matrices. -/
theorem extendedIndicator_isSymmetricSpectralFunction_of_isSymmetricSpectralSet
    {T : Set (Matrix (Fin m) (Fin n) ℝ)} (hT : IsSymmetricSpectralSet T) :
    IsSymmetricSpectralFunction (extendedIndicator T) := by
  rcases hT with ⟨C, hTC⟩
  exact ⟨associated_set_factorization_of_extendedIndicator hTC⟩

end Matrix

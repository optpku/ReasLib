import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_14
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1944a1026302f0cc215b7876





-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

section

variable {n : ℕ}

local notation "𝕊" => symmetricMatrices n

/- Definition 7.14 is `source-facing`: it defines a class of subsets of the symmetric-matrix space
by requiring their indicator functions to factor through the ordered eigenvalue map via the
indicator of a permutation symmetric set in `ℝ^n`. The owner abstractions already present in the
project for this are `extendedIndicator`, `IsPermutationSymmetricFunction`, and
`symmetricEigenvalues`. -/

/-  A set `C ⊆ ℝ^n` is associated to a set `T ⊆ 𝕊^n` when the indicator of `T` is the
indicator of `C` composed with the ordered eigenvalue map, and the indicator of `C` is
permutation symmetric. -/

def recovered_0 (T : Set 𝕊) (C : Set (Fin n → ℝ)) : Prop :=
  IsPermutationSymmetricFunction (extendedIndicator C) ∧
    extendedIndicator T = extendedIndicator C ∘ symmetricEigenvalues_7_23

/-  Definition 7.14: a set `T ⊆ 𝕊^n` is symmetric spectral when its indicator function is the
indicator of a permutation symmetric set in `ℝ^n` composed with the ordered eigenvalue map; such
a set `C` is an associated set. -/

example : @recovered_0 = @_root_.IsAssociatedSymmetricSpectralSet := rfl
#print axioms recovered_0

def recovered_1 (T : Set 𝕊) : Prop :=
  ∃ C : Set (Fin n → ℝ), IsAssociatedSymmetricSpectralSet T C

-- Proof sketch: unfold `IsSymmetricSpectralSet`; the statement is exactly the existential
-- packaging of the associated-set relation introduced just above.
/-  A set in `𝕊^n` is symmetric spectral exactly when it admits an associated set in eigenvalue
coordinates. -/

example : @recovered_1 = @_root_.IsSymmetricSpectralSet := rfl
#print axioms recovered_1

theorem recovered_2 (T : Set 𝕊) :
    IsSymmetricSpectralSet T ↔
      ∃ C : Set (Fin n → ℝ), IsAssociatedSymmetricSpectralSet T C := by
  first
  | exact _root_.isSymmetricSpectralSet_iff_exists_associatedSet
  | exact _root_.isSymmetricSpectralSet_iff_exists_associatedSet (T := T)
  | solve | apply _root_.isSymmetricSpectralSet_iff_exists_associatedSet <;> assumption

#print axioms recovered_2

theorem recovered_3
    {T : Set 𝕊} {C : Set (Fin n → ℝ)} (hTC : IsAssociatedSymmetricSpectralSet T C) :
    HasPermutationSymmetricEigenvalueFactorization (extendedIndicator T) := by
  first
  | exact _root_.associated_set_factorization_of_extendedIndicator
  | exact _root_.associated_set_factorization_of_extendedIndicator (T := T) (C := C) (hTC := hTC)
  | solve | apply _root_.associated_set_factorization_of_extendedIndicator <;> assumption

#print axioms recovered_3

theorem recovered_4
    {T : Set 𝕊} (hT : IsSymmetricSpectralSet T) :
    IsSymmetricSpectralFunction (extendedIndicator T) := by
  first
  | exact _root_.extendedIndicator_isSymmetricSpectralFunction_of_isSymmetricSpectralSet
  | exact _root_.extendedIndicator_isSymmetricSpectralFunction_of_isSymmetricSpectralSet (T := T) (hT := hT)
  | solve | apply _root_.extendedIndicator_isSymmetricSpectralFunction_of_isSymmetricSpectralSet <;> assumption

#print axioms recovered_4
end


end


end Recovery_F_1944a1026302f0cc215b7876

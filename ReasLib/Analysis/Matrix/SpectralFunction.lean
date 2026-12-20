/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.Spectrum
public import ReasLib.Analysis.Matrix.SingularValues
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Analysis.FunctionSymmetry.AbsoluteSymmetry
import ReasLib.Analysis.Matrix.RectangularSVD

/-!
# Spectral functions on real matrices

A proper extended-real-valued function is spectral when it factors through the
eigenvalue coordinates of a real symmetric matrix or through the singular-value
coordinates of a real rectangular matrix. The associated function is the proper
profile on those coordinates. On rectangular matrices, an associated profile
invariant under permutations and sign changes gives a symmetric spectral function.
Rectangular diagonal matrices provide witnesses that the lift has a nonempty effective
domain.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 7.
-/

@[expose] public section

noncomputable section

namespace Function

/-- A proper extended-real-valued function on real symmetric `n × n` matrices is
spectral when it factors through the Hermitian eigenvalue-coordinate map of a proper function on
`ℝ^n`; any such factor is an associated function. -/
class IsSpectralFunction {n : ℕ}
    (g : {A : Matrix (Fin n) (Fin n) ℝ // Matrix.IsSymm A} → EReal) : Prop
    extends IsProperExtendedRealFunction g where
  associatedFunction_exists :
    ∃ f : (Fin n → ℝ) → EReal, IsProperExtendedRealFunction f ∧
      ∀ X : {A : Matrix (Fin n) (Fin n) ℝ // Matrix.IsSymm A}, g X = f X.property.isHermitian_of_real.eigenvalues

-- Proof sketch: unpack `Function.IsSpectralFunction`; it consists exactly of properness of `g`
-- together with the existence of a proper function on `ℝ^n` whose composition with
-- `Matrix.IsHermitian.eigenvalues` recovers `g`.
/-- A function on real symmetric matrices is spectral exactly when it is proper and equals a proper
profile on `ℝ^n` composed with the Hermitian eigenvalue-coordinate map. -/
theorem isSpectralFunction_iff_exists_associatedFunction {n : ℕ}
    (g : {A : Matrix (Fin n) (Fin n) ℝ // Matrix.IsSymm A} → EReal) :
    IsSpectralFunction g ↔
      IsProperExtendedRealFunction g ∧
        ∃ f : (Fin n → ℝ) → EReal, IsProperExtendedRealFunction f ∧
          ∀ X : {A : Matrix (Fin n) (Fin n) ℝ // Matrix.IsSymm A}, g X = f X.property.isHermitian_of_real.eigenvalues := by
  constructor
  · intro hg
    -- Read the properness field and the associated eigenvalue factorization directly from the
    -- class data.
    exact ⟨hg.toIsProperExtendedRealFunction, hg.associatedFunction_exists⟩
  · rintro ⟨hgProper, hfactorization⟩
    -- Repackage the properness datum and the associated-function witness into the class.
    exact
      { toIsProperExtendedRealFunction := hgProper
        associatedFunction_exists := hfactorization }

/-- The constant zero extended-real-valued function on real symmetric matrices is spectral. -/
instance instIsSpectralFunctionOfNatEReal {n : ℕ} :
    IsSpectralFunction
      (fun _ : {A : Matrix (Fin n) (Fin n) ℝ // Matrix.IsSymm A} ↦ (0 : EReal)) := by
  refine
    { toIsProperExtendedRealFunction := ?_
      associatedFunction_exists := ?_ }
  · refine
      { ne_bot := ?_
        effective_domain_nonempty := ?_ }
    · -- The constant zero function never takes the value `-∞`.
      intro X
      simp
    · -- The zero symmetric matrix is in the effective domain because the function value is finite.
      refine ⟨⟨0, Matrix.isSymm_zero⟩, ?_⟩
      simp [effective_domain]
  · -- Choose the constant zero function on eigenvalue coordinates as the associated function.
    refine ⟨fun _ : Fin n → ℝ ↦ (0 : EReal), ?_, ?_⟩
    · refine
        { ne_bot := ?_
          effective_domain_nonempty := ?_ }
      · -- The associated function is also constant zero, so it never attains `-∞`.
        intro x
        simp
      · -- The zero vector witnesses a finite associated-function value.
        refine ⟨0, ?_⟩
        simp [effective_domain]
    · -- Composing the constant zero profile with `Matrix.IsHermitian.eigenvalues` is still the zero function.
      intro X
      simp

end Function

namespace Matrix

variable {m n : ℕ}

/-- A proper extended-real-valued function on `ℝ^(m × n)` is spectral when it
factors through the singular-value function via some proper extended-real-valued function on
`ℝ^(min m n)`; any such factor is an associated function. -/
class IsSpectralFunction (g : Matrix (Fin m) (Fin n) ℝ → EReal) : Prop
    extends IsProperExtendedRealFunction g where
  associatedFunction_exists :
    ∃ f : (Fin (min m n) → ℝ) → EReal,
      IsProperExtendedRealFunction f ∧ g = f ∘ singular_value_function

-- Proof sketch: unpack the class definition; it records exactly the properness of `g` together
-- with the existence of a proper associated function on singular-value coordinates whose
-- composition with `singular_value_function` recovers `g`.
/-- A function on real `m × n` matrices is spectral exactly when it is proper and equals a proper
associated function on singular-value coordinates composed with `singular_value_function`. -/
theorem isSpectralFunction_iff_exists_associatedFunction
    (g : Matrix (Fin m) (Fin n) ℝ → EReal) :
    IsSpectralFunction g ↔
      IsProperExtendedRealFunction g ∧
        ∃ f : (Fin (min m n) → ℝ) → EReal,
          IsProperExtendedRealFunction f ∧ g = f ∘ singular_value_function := by
  constructor
  · intro hg
    -- Read the properness field and the associated singular-value factorization from the class.
    exact ⟨hg.toIsProperExtendedRealFunction, hg.associatedFunction_exists⟩
  · rintro ⟨hgProper, hfactorization⟩
    -- Repackage the properness datum and associated-function witness into the class.
    exact
      { toIsProperExtendedRealFunction := hgProper
        associatedFunction_exists := hfactorization }

/-- The constant zero extended-real-valued function on real `m × n` matrices is spectral. -/
instance instIsSpectralFunctionOfNatEReal :
    IsSpectralFunction (fun _ : Matrix (Fin m) (Fin n) ℝ ↦ (0 : EReal)) := by
  -- Use the proper constant zero profile on singular-value coordinates.
  refine
    { toIsProperExtendedRealFunction := ?_
      associatedFunction_exists := ?_ }
  · simpa [Function.toEReal, Function.comp_def] using
      (Function.toEReal_isProper (fun _ : Matrix (Fin m) (Fin n) ℝ ↦ (0 : ℝ)))
  · refine ⟨fun _ : Fin (min m n) → ℝ ↦ (0 : EReal), ?_, ?_⟩
    · simpa [Function.toEReal, Function.comp_def] using
        (Function.toEReal_isProper (fun _ : Fin (min m n) → ℝ ↦ (0 : ℝ)))
    · -- Both functions evaluate to zero on every matrix.
      funext X
      simp [Function.comp_apply]

/-- An extended-real-valued function `g` on real rectangular matrices has an absolutely
permutation symmetric singular-value factorization if it is the composition of the ordered
singular-value map with an absolutely permutation symmetric profile. -/
inductive HasAbsolutelyPermutationSymmetricSingularValueFactorization
    (g : Matrix (Fin m) (Fin n) ℝ → EReal) : Prop
  | mk
      (associatedFunction : (Fin (min m n) → ℝ) → EReal)
      (associatedFunction_isAbsolutelyPermutationSymmetric :
        Function.IsAbsolutelyPermutationSymmetric associatedFunction)
      (comp_eq : g = associatedFunction ∘ singular_value_function) :
      HasAbsolutelyPermutationSymmetricSingularValueFactorization g

/-- An extended-real-valued function on real rectangular matrices is proper if it admits an
absolutely permutation symmetric singular-value factorization. -/
theorem HasAbsolutelyPermutationSymmetricSingularValueFactorization.isProper
    {g : Matrix (Fin m) (Fin n) ℝ → EReal}
    (hg : HasAbsolutelyPermutationSymmetricSingularValueFactorization g) :
    IsProperExtendedRealFunction g := by
  rcases hg with ⟨f, hf_abs, hcomp⟩
  refine
    { ne_bot := ?_
      effective_domain_nonempty := ?_ }
  · intro X
    rw [hcomp]
    exact hf_abs.ne_bot (singular_value_function X)
  · rcases hf_abs.effective_domain_nonempty with ⟨x, hx_mem⟩
    have hx : f x < ⊤ := by
      simpa [mem_effective_domain] using hx_mem
    have hx_desc :
        f x = f (Function.descendingRearrangement (fun i ↦ |x i|)) :=
      hf_abs.map_eq_abs_descendingRearrangement x
    rcases
      exists_matrix_singular_value_eq_abs_descendingRearrangement (m := m) (n := n) x
        with ⟨X, hX⟩
    refine ⟨X, ?_⟩
    -- Realize the rearranged profile as singular values to obtain a finite value on matrices.
    simpa [mem_effective_domain, hcomp, hX, hx_desc] using hx

/-- An extended-real-valued function on real `m × n` matrices is symmetric spectral when it
factors through the ordered singular-value map via a proper, absolutely permutation symmetric
function on `ℝ^(min m n)`. -/
class IsSymmetricSpectralFunction (g : Matrix (Fin m) (Fin n) ℝ → EReal) : Prop where
  has_absolutely_permutation_symmetric_singular_value_factorization :
    HasAbsolutelyPermutationSymmetricSingularValueFactorization g

/-- A symmetric spectral function is proper by its absolutely permutation symmetric
singular-value factorization. -/
instance instIsProperExtendedRealFunctionFinRealOfIsSymmetricSpectralFunction
    (g : Matrix (Fin m) (Fin n) ℝ → EReal) [hg : IsSymmetricSpectralFunction g] :
    IsProperExtendedRealFunction g :=
  hg.has_absolutely_permutation_symmetric_singular_value_factorization.isProper

/-- A symmetric spectral function is spectral, with the same associated profile. -/
instance instIsSpectralFunctionOfIsSymmetricSpectralFunction
    {g : Matrix (Fin m) (Fin n) ℝ → EReal} [hg : IsSymmetricSpectralFunction g] :
    IsSpectralFunction g := by
  have hfactor := hg.has_absolutely_permutation_symmetric_singular_value_factorization
  refine
    { toIsProperExtendedRealFunction := hfactor.isProper
      associatedFunction_exists := ?_ }
  rcases hfactor with ⟨f, hf_abs, hcomp⟩
  exact ⟨f, hf_abs.toIsProperExtendedRealFunction, hcomp⟩

/-- An extended-real-valued function on real `m × n` matrices is symmetric spectral exactly when
it is proper and factors through the ordered singular-value map via an absolutely permutation
symmetric associated function. -/
theorem isSymmetricSpectralFunction_iff_exists_associatedFunction
    (g : Matrix (Fin m) (Fin n) ℝ → EReal) :
    IsSymmetricSpectralFunction g ↔
      IsProperExtendedRealFunction g ∧
        ∃ f : (Fin (min m n) → ℝ) → EReal,
          Function.IsAbsolutelyPermutationSymmetric f ∧
            g = f ∘ singular_value_function := by
  constructor
  · intro hg
    have hfactor := hg.has_absolutely_permutation_symmetric_singular_value_factorization
    refine ⟨hfactor.isProper, ?_⟩
    rcases hfactor with ⟨f, hf_abs, hcomp⟩
    exact ⟨f, hf_abs, hcomp⟩
  · rintro ⟨_, ⟨f, hf_abs, hcomp⟩⟩
    exact ⟨HasAbsolutelyPermutationSymmetricSingularValueFactorization.mk f hf_abs hcomp⟩

/-- The constant zero extended-real-valued function on real `m × n` matrices is symmetric
spectral, with the constant zero associated profile. -/
instance instIsSymmetricSpectralFunctionOfNatEReal :
    IsSymmetricSpectralFunction (fun _ : Matrix (Fin m) (Fin n) ℝ ↦ (0 : EReal)) :=
  ⟨HasAbsolutelyPermutationSymmetricSingularValueFactorization.mk
    (fun _ : (Fin (min m n) → ℝ) ↦ (0 : EReal))
    Function.IsAbsolutelyPermutationSymmetric.zero_instance rfl⟩

end Matrix

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Analysis/Complex/Polynomial/Basic.lean
  StacksCore/FieldTheory/Galois/GaloisClosure.lean
  StacksCore/FieldTheory/PrimeField.lean
  StacksCore/FieldTheory/RatFunc/Basic.lean
  StacksCore/FieldTheory/SplittingField/Construction.lean
  StacksCore/NumberTheory/Cyclotomic/Basic.lean
  StacksCore/RingTheory/Algebraic/Basic.lean
  StacksCore/RingTheory/AlgebraicIndependent/TranscendenceBasis.lean
  StacksCore/RingTheory/LinearDisjoint.lean
  StacksCore/RingTheory/Norm/Transitivity.lean
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.FieldTheory.PrimeField
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.LinearDisjoint
public import Mathlib.RingTheory.Norm.Transitivity
import ReasLib.Tactic.StacksAttribute

/-! # Stacks Project references for algebraic extensions, bases of transcendence and norms -/

add_to_stacks 030E "4, correctness" isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic

add_to_stacks 030F "first part" exists_isTranscendenceBasis

add_to_stacks 09FK RatFunc.instIsFractionRingPolynomial

add_to_stacks 09FR Subfield.bot_eq_of_charZero
add_to_stacks 09FR Subfield.bot_eq_of_zmod_algebra

add_to_stacks 09HU "smallest" Polynomial.SplittingField.lift
add_to_stacks 09HU "unique up to (not necessarily unique) isomorphism"
  Polynomial.IsSplittingField.algEquiv

add_to_stacks 09I5 Complex.isAlgClosed

add_to_stacks 09IF Subalgebra.linearDisjoint_iff_injective

add_to_stacks 0BIJ "norm" Algebra.norm_norm

add_to_stacks 0BMD Algebra.IsAlgebraic.algEquivEquivAlgHom

add_to_stacks 0BU2 "1" FiniteGaloisIntermediateField.instLattice
add_to_stacks 0BU2 "2" FiniteGaloisIntermediateField.adjoin
add_to_stacks 0BU2 "3, 4" AlgEquiv.restrictNormalHom_surjective

add_to_stacks 0EXN IsCyclotomicExtension.isGalois

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/FieldTheory/MvRatFunc/Algebra.lean
-/

module

public import Mathlib.Tactic.ScopedNS
public import Mathlib.RingTheory.Algebraic.Integral
public import ReasLib.FieldTheory.MvRatFunc.Basic

/-! # Change of coefficients in multivariate rational function fields
-/

@[expose] public section

namespace MvRatFunc

/-! The coefficient map acts on the polynomials and on their fraction fields.
Use `open scoped MvRatFunc.Coefficients` to select both actions. -/
scoped[MvRatFunc.Coefficients] attribute [instance] MvPolynomial.algebraMvPolynomial

open scoped MvRatFunc.Coefficients

/-- The `MvRatFunc σ R`-algebra structure on `MvRatFunc σ S` induced by an algebra map
`R → S` (with `FaithfulSMul R S`, so that `R` is a domain and the algebra map descends
to fraction rings). -/
noncomputable abbrev algebra (R S σ : Type*)
    [CommRing R] [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S] :
    Algebra (MvRatFunc σ R) (MvRatFunc σ S) :=
  have : IsDomain R := .of_faithfulSMul R S
  FractionRing.liftAlgebra (MvPolynomial σ R) (MvRatFunc σ S)

scoped[MvRatFunc.Coefficients] attribute [instance] MvRatFunc.algebra

/-- The square `MvPolynomial σ R → MvRatFunc σ R → MvRatFunc σ S` and
`MvPolynomial σ R → MvPolynomial σ S → MvRatFunc σ S` commutes, allowing us to rewrite
out of the `MvRatFunc.algebra` instance. -/
@[simp] theorem algebraMap_algebraMap_mvPolynomial (R S σ : Type*) [CommRing R] [CommRing S]
    [IsDomain S] [Algebra R S] [FaithfulSMul R S] (p : MvPolynomial σ R) :
    algebraMap (MvRatFunc σ R) (MvRatFunc σ S) (algebraMap (MvPolynomial σ R) (MvRatFunc σ R) p) =
    algebraMap (MvPolynomial σ S) (MvRatFunc σ S)
      (algebraMap (MvPolynomial σ R) (MvPolynomial σ S) p) := by
  simp_rw [← Algebra.algHom_apply R, ← AlgHom.comp_apply]
  congr
  ext
  simp only [AlgHom.coe_comp, IsScalarTower.coe_toAlgHom', Function.comp_apply,
    ← IsScalarTower.algebraMap_apply, MvPolynomial.algebraMap_def, MvPolynomial.map_X]
  simp [IsScalarTower.algebraMap_apply (MvPolynomial σ R) (MvPolynomial σ S) (MvRatFunc σ S)]

/-- For a free algebraic extension `S/R`, the rational function field `MvRatFunc σ S` is
finite over `MvRatFunc σ R` iff `S` is finite over `R`. -/
@[simp] theorem finite_iff (R S σ : Type*) [CommRing R] [CommRing S]
    [IsDomain S] [Algebra R S] [Algebra.IsAlgebraic R S] [Module.Free R S] :
    Module.Finite (MvRatFunc σ R) (MvRatFunc σ S) ↔ Module.Finite R S := by
  have : IsDomain R := .of_faithfulSMul R S
  rw [← Module.rank_lt_aleph0_iff, ← Module.rank_lt_aleph0_iff,
    Algebra.IsAlgebraic.rank_fractionRing_mvPolynomial (R := R) (S := S) σ]
  simp

end MvRatFunc

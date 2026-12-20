/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Ext.Functor
public import ReasLib.Algebra.Homology.DerivedCategory.TwoTerm.Representative
public import ReasLib.CategoryTheory.DerivedCategory.Ext
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ext annihilation for two-term complexes

This file owns the equivalent Ext-annihilation and differential-factorization conditions for a
derived module concentrated in degrees `-1` and `0`.

@stack 0G9F
@stack 0G9J
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.DerivedCategory.Ext
open scoped DerivedExt

noncomputable section

universe u

namespace CategoryTheory

section

variable {R : Type u} [CommRing R]

/-- Scalar multiplication by `a` on degree `-1` factors through the differential
`P⁻¹ ⟶ P⁰`. -/
@[stacks 0G9F "scalar factorization through a two-term differential"]
def smulFactorsThroughDifferentialAtNegOne
    (P : CochainComplex (ModuleCat R) ℤ) (a : R) : Prop :=
  ∃ h : P.X 0 ⟶ P.X (-1),
    P.d (-1) 0 ≫ h = ModuleCat.ofHom (LinearMap.lsmul R (P.X (-1)) a)

/-- The ideal `I` annihilates `Ext¹_R(K, N)` for every `R`-module `N`. -/
@[stacks 0G9F "Ext-one annihilation"]
def twoTermExtOneAnnihilatedByIdeal
    (K : DerivedCategory (ModuleCat R)) (I : Ideal R) : Prop :=
  ∀ N : ModuleCat R, I ≤ Module.annihilator R ((moduleFunctor K (1 : ℤ)).obj N)

/- Proof strategy: unfold the annihilator condition and the module structure on
`moduleFunctor K 1`.  Identify scalar multiplication on an Ext class with composition by the
shifted single-complex morphism induced by `LinearMap.lsmul`, then simplify the degree shift. -/

/-- There is a free two-term representative on which every scalar in `I` factors through the
differential. -/
@[stacks 0G9F "free representative factorization condition"]
def admits_two_term_free_representative_with_ideal_factorization
    (K : DerivedCategory (ModuleCat R)) (I : Ideal R) : Prop :=
  ∃ P : CochainComplex (ModuleCat R) ℤ,
    IsTwoTermRepresentative K P ∧ Module.Free R (P.X 0) ∧
      ∀ a : I, smulFactorsThroughDifferentialAtNegOne P (a : R)

/-- Every projective two-term representative has the scalar-factorization property for `I`. -/
@[stacks 0G9F "projective representative factorization condition"]
def all_two_term_projective_representatives_have_ideal_factorization
    (K : DerivedCategory (ModuleCat R)) (I : Ideal R) : Prop :=
  ∀ (P : CochainComplex (ModuleCat R) ℤ)
    (_ : IsTwoTermRepresentative K P) (_ : Projective (P.X 0)) (a : I),
    smulFactorsThroughDifferentialAtNegOne P (a : R)

/-- The ideal `I` annihilates `Ext¹_R(K, N)` for every finite `R`-module `N`. -/
@[stacks 0G9F "Ext-one annihilation on finite modules"]
def twoTermExtOneAnnihilatedByIdealOnFiniteModules
    (K : DerivedCategory (ModuleCat R)) (I : Ideal R) : Prop :=
  ∀ (N : ModuleCat R) (_ : Module.Finite R N),
    I ≤ Module.annihilator R ((moduleFunctor K (1 : ℤ)).obj N)

/- Proof strategy: repeat `twoTermExtOneAnnihilatedByIdeal_iff` with the finite-module binder;
unfold the restricted predicate and use the same scalar-action/composition formula pointwise. -/

/-- There is a finite free two-term representative, finite also in degree `-1`, on which every
scalar in `I` factors through the differential. -/
@[stacks 0G9F "finite free representative factorization condition"]
def admits_two_term_finite_free_representative_with_ideal_factorization
    (K : DerivedCategory (ModuleCat R)) (I : Ideal R) : Prop :=
  ∃ P : CochainComplex (ModuleCat R) ℤ,
    IsTwoTermRepresentative K P ∧ Module.Free R (P.X 0) ∧ Module.Finite R (P.X 0) ∧
      Module.Finite R (P.X (-1)) ∧
        ∀ a : I, smulFactorsThroughDifferentialAtNegOne P (a : R)

/- Proof strategy: choose a free two-term representative with `IsTwoTermRepresentative.exists_free`.
Use `TwoTermMorphism.extOne_precomposition_eq_zero_iff` to translate scalar annihilation into
factorization through its differential; transport the factorization between projective
representatives via the homotopy comparison, then close the three implications with
`List.tfae_finish`. -/

/- Proof strategy: start from `two_term_ext1_annihilated_tfae`; use
`IsTwoTermRepresentative.exists_finiteFree` to obtain the finite representative and the
Noetherian finite-test theorem for the coherent Ext-one functor to pass between all modules and
finite modules.  Assemble all five implications with `List.tfae_finish`. -/

/- Proof strategy: use naturality of the degree-one Ext functor to compare scalar actions after
precomposition with `α`.  The two-term endomorphism cancellation theorem makes this
precomposition faithful under the `H⁰`-isomorphism and `H⁻¹`-epimorphism hypotheses, so the
annihilation formula for `K` transfers to `K'`. -/

end

end CategoryTheory

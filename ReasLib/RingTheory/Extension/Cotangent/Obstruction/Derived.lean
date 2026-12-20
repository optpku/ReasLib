/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Extension.Cotangent.Obstruction
public import Mathlib.Algebra.Homology.Single
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Ext.Functor
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.BaseChange
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Canonical
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Derived
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.ExtendScalars
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.SquareZeroComparison

/-! # Derived comparisons for presentation obstruction modules -/

@[expose] public section

set_option backward.privateInPublic true
open CategoryTheory Algebra Algebra.Generators Algebra.Extension MvPolynomial
open scoped NaiveCotangent
noncomputable section
universe u
namespace Algebra.NaiveCotangent.Obstruction

/-- Derived morphism associated to a chain map into a degree-one single complex. -/
private def derivedFromSingle {R : Type u} [CommRing R]
    {K : ChainComplex (ModuleCat R) ℕ} {N : ModuleCat R}
    (toSingle : K ⟶
      (HomologicalComplex.single (ModuleCat R) (ComplexShape.down ℕ) 1).obj N) :
    DerivedCategory.Q.obj (K.extend ComplexShape.embeddingDownNat) ⟶
      ((DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)).obj N)⟦(1 : ℤ)⟧ :=
  DerivedCategory.Q.map (HomologicalComplex.extendMap toSingle
      ComplexShape.embeddingDownNat) ≫
    DerivedCategory.Q.map
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat
        N 1 (-1 : ℤ) rfl).hom ≫
    ((DerivedCategory.singleFunctors (ModuleCat R)).shiftIso (1 : ℤ) (-1) 0
      (add_neg_cancel (1 : ℤ))).inv.app N

/-- The two-term tensor model of `NL{R⁄Λ} ⊗_R A` along `φ`. -/
def tensorModel {Λ ι A : Type u} [CommRing Λ] [CommRing A] [Algebra Λ A]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A) :
    ChainComplex (ModuleCat A) ℕ :=
  -- Local instance justification (noncanonical choice): the R-algebra structure on A is induced by explicit φ; competing algebra maps prevent a global inferred choice.
  letI : Algebra (MvPolynomial ι Λ ⧸ J) A := φ.toRingHom.toAlgebra
  -- Local instance justification (noncanonical choice): the tower Λ → R → A is induced by φ.
  letI : IsScalarTower Λ (MvPolynomial ι Λ ⧸ J) A :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  NaiveCotangent.BaseChange.tensorModel (Generators.naive (I := J)).toExtension

/-- The structure map of `π.toRingHom.toAlgebra` is surjective. -/
private theorem squareZero_algebraMap_surjective {Λ A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A] (π : A' →ₐ[Λ] A)
    [π.toRingHom.IsSquareZeroExtension] :
    Function.Surjective (@algebraMap A' A _ _ (π.toRingHom.toAlgebra)) :=
  (inferInstance : π.toRingHom.IsSquareZeroExtension).surjective

/-- The empty-generator presentation of a square-zero surjection. -/
private def squareZeroPresentation {Λ A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A] (π : A' →ₐ[Λ] A)
    [π.toRingHom.IsSquareZeroExtension] :
    @Generators A' A PEmpty.{u + 1} _ _ (π.toRingHom.toAlgebra) :=
  @Generators.ofSurjectiveAlgebraMap A' A _ _ (π.toRingHom.toAlgebra)
    (squareZero_algebraMap_surjective π)

/-- The two-term naive cotangent complex of the empty presentation of `π`. -/
private abbrev squareZeroComplex {Λ A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A] (π : A' →ₐ[Λ] A)
    [π.toRingHom.IsSquareZeroExtension] :
    ChainComplex (ModuleCat A) ℕ :=
  -- Local instance justification (noncanonical choice): the A'-algebra structure on A is induced by explicit π; competing algebra maps prevent a global inferred choice.
  letI : Algebra A' A := π.toRingHom.toAlgebra
  Extension.NaiveCotangent.complex (squareZeroPresentation π).toExtension

/-- The lifted conormal module of the empty presentation of `π`. -/
private abbrev squareZeroLift {Λ A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A] (π : A' →ₐ[Λ] A)
    [π.toRingHom.IsSquareZeroExtension] : Type u :=
  -- Local instance justification (noncanonical choice): the A'-algebra structure on A is induced by explicit π; competing algebra maps prevent a global inferred choice.
  letI : Algebra A' A := π.toRingHom.toAlgebra
  Extension.NaiveCotangent.Lift (squareZeroPresentation π).toExtension

end Algebra.NaiveCotangent.Obstruction

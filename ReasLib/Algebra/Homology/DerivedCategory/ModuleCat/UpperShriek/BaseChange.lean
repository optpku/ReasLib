/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Category.ModuleCat.Tor.Independence
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Pushout.Comparison
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Functoriality
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
public import ReasLib.Algebra.Homology.DerivedCategory.InjectiveAmplitude
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction.Composition
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Equivalence
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Composition
public import ReasLib.RingTheory.Algebra.TensorProduct.BaseChange

/-!
# Base change of upper shriek presentations

A polynomial presentation of an (R)-algebra (A) gives a map from the polynomial ring
over (R') to (A \otimes_R R'). The coefficients act through the right tensor factor,
and each variable maps to the image of its original value through the left tensor factor.

For a presentation of the algebra map, the polynomial ring over (R') is canonically
isomorphic to the scalar extension of the original polynomial ring. Tensoring that scalar
extension over the original polynomial ring with (A) identifies the target with
(A \otimes_R R').
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct Algebra.TensorProduct.Right

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.UpperShriek.Presentation

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- The polynomial map defined by the presentation's variable images and the new coefficients.
This map is defined for any `f`; surjectivity requires `f` to be the actual `R`-algebra map. -/
noncomputable def baseChangeMap {f : R →+* A} (p : Presentation f)
    (R' : Type u) [CommRing R'] [Algebra R R'] :
    MvPolynomial (Fin p.n) R' →+* A ⊗[R] R' :=
  MvPolynomial.eval₂Hom
    (Algebra.TensorProduct.includeRight : R' →ₐ[R] A ⊗[R] R').toRingHom
    (fun i : Fin p.n ↦
      (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] R') (p.map (MvPolynomial.X i)))

section Comparison

variable (p : Presentation (algebraMap R A))

-- Local instance justification (noncanonical choice): the chosen presentation `p` determines the intermediate polynomial-algebra structure on `A`.
local instance presentationAlgebra : Algebra (MvPolynomial (Fin p.n) R) A :=
  p.map.toAlgebra

-- Local instance justification (noncanonical choice): `p.map_comp` determines scalar-tower compatibility for the chosen presentation.
local instance presentationScalarTower :
    IsScalarTower R (MvPolynomial (Fin p.n) R) A :=
  IsScalarTower.of_algebraMap_eq' p.map_comp.symm

/-- The polynomial/tensor equivalence used to compare the two coefficient-extension routes. -/
noncomputable def baseChangePolynomialEquiv
    (R' : Type u) [CommRing R'] [Algebra R R'] :
    R' ⊗[R] MvPolynomial (Fin p.n) R ≃+* MvPolynomial (Fin p.n) R' :=
  (MvPolynomial.algebraTensorAlgEquiv R R').toRingEquiv

/-- The iterated tensor-product target of the presentation is canonically the base-changed
target ring `A ⊗[R] R'`. -/
noncomputable def torBaseChangeTargetEquiv
    (R' : Type u) [CommRing R'] [Algebra R R'] :
    ((R' ⊗[R] MvPolynomial (Fin p.n) R) ⊗[MvPolynomial (Fin p.n) R] A) ≃+*
      A ⊗[R] R' :=
  (Algebra.TensorProduct.baseChangeRight :
      (R' ⊗[R] MvPolynomial (Fin p.n) R) ⊗[MvPolynomial (Fin p.n) R] A ≃+*
        R' ⊗[R] A).trans
    (Algebra.TensorProduct.comm R R' A).toRingEquiv

end Comparison

end CategoryTheory.ModuleCat.UpperShriek.Presentation

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import ReasLib.RingTheory.Sequence.Koszul.Homology.First
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison with first homology of the full Koszul complex

The explicit low-degree model for first Koszul homology maps canonically to the `2, 1, 0`
truncation of the tensor Koszul complex.  Its middle and right components are the standard
degree-one and degree-zero exterior-power identifications, while its left component sends a
matrix of coefficients to the corresponding linear combination of elementary two-forms.

@stack 062E
-/

@[expose] public section

noncomputable section

universe u

namespace KoszulComplex.Homology.H1.Comparison

open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped TensorProduct

variable {R : Type u} [CommRing R] {n : ℕ}
variable (f : Fin n → R) (N : Type u) [AddCommGroup N] [Module R N]

/-- The standard basis vector of `Fin n → R` used in the low-degree comparison. -/
@[stacks 062E "basis vector for the first Koszul homology comparison"]
abbrev basisVector (i : Fin n) : Fin n → R :=
  Pi.basisFun R (Fin n) i

/-- The elementary degree-two tensor associated to a pair of basis vectors. -/
@[stacks 062E "elementary degree-two Koszul tensor"]
def elementaryTwoTensor (ij : Fin n × Fin n) :
    N →ₗ[R] N ⊗[R] ⋀[R]^2 (Fin n → R) :=
  (TensorProduct.mk R N (⋀[R]^2 (Fin n → R))).flip
    (exteriorPower.leftWedgeOne (basisVector (R := R) ij.1)
      (basisVector (R := R) ij.2))

/-- The degree-two component of the comparison from the explicit low-degree model to the
tensor Koszul complex. -/
@[stacks 062E "degree-two map in the first Koszul homology comparison"]
def degreeTwoMap :
    (Fin n × Fin n → N) →ₗ[R] N ⊗[R] ⋀[R]^2 (Fin n → R) :=
  LinearMap.lsum R (fun _ : Fin n × Fin n ↦ N) R
    (elementaryTwoTensor (R := R) N)

/-- The canonical identification of the degree-one tensor Koszul term with `Fin n → N`. -/
@[stacks 062E "degree-one identification in the first Koszul homology comparison"]
def degreeOneEquiv :
    N ⊗[R] ⋀[R]^1 (Fin n → R) ≃ₗ[R] Fin n → N :=
  (exteriorPower.oneEquiv R (Fin n → R)).lTensor N ≪≫ₗ
    TensorProduct.piScalarRight R R N (Fin n)

/-- The inverse degree-one identification, regarded as a morphism in `ModuleCat R`. -/
@[stacks 062E "degree-one map in the first Koszul homology comparison"]
abbrev degreeOneMap :
    ModuleCat.of R (Fin n → N) ⟶
      ModuleCat.of R (N ⊗[R] ⋀[R]^1 (Fin n → R)) :=
  (degreeOneEquiv (R := R) N).symm.toModuleIso.hom

/-- The canonical identification of the degree-zero tensor Koszul term with `N`. -/
@[stacks 062E "degree-zero identification in the first Koszul homology comparison"]
def degreeZeroEquiv :
    N ⊗[R] ⋀[R]^0 (Fin n → R) ≃ₗ[R] N :=
  (exteriorPower.zeroEquiv R (Fin n → R)).lTensor N ≪≫ₗ
    TensorProduct.rid R N

/-- The inverse degree-zero identification, regarded as a morphism in `ModuleCat R`. -/
@[stacks 062E "degree-zero map in the first Koszul homology comparison"]
abbrev degreeZeroMap :
    ModuleCat.of R N ⟶ ModuleCat.of R (N ⊗[R] ⋀[R]^0 (Fin n → R)) :=
  (degreeZeroEquiv (R := R) (n := n) N).symm.toModuleIso.hom

end KoszulComplex.Homology.H1.Comparison

namespace KoszulComplex.Homology.H1

open CategoryTheory.Limits

variable {R : Type u} [CommRing R] {n : ℕ}
variable (f : Fin n → R) (N : Type u) [AddCommGroup N] [Module R N]

end KoszulComplex.Homology.H1

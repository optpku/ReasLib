/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.FieldTheory.TensorProduct.Branch
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Integral-closure base change for DVR extensions

This module owns the canonical comparison map on the integral closures occurring in a reduced
tensor-product base change.  The reduced tensor product is a ring (not generally a field);
field and DVR structures enter only after a branch is selected.  The module is independent of the
Chapter 15 source files; the weak-solution predicates use this map as their branch algebra.

@stack 09EM
-/

open scoped TensorProduct

universe u v w x y z

-- Local instance justification (instance diamond): the tensor product exposes left and right
-- algebra actions with the same underlying scalar map; select the right action only while
-- constructing the canonical `A`-algebra map through the right tensor factor.
attribute [local instance] Algebra.TensorProduct.rightAlgebra

namespace integralClosure.BaseChange

section Core

variable {A : Type u} {K : Type w} {L : Type x} {K1 : Type y}
variable [CommRing A]
variable [Field K] [Algebra A K]
variable [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
variable [Field K1] [Algebra A K1] [Algebra K K1] [IsScalarTower A K K1]

/-- The canonical `A`-algebra map from `K₁` to the reduced tensor-product base change of `L`.
This is the right tensor-factor map followed by quotienting by the nilradical. -/
@[stacks 09EM "right tensor factor in a reduced tensor-product base change"]
abbrev rightFactor :
    K1 →ₐ[A] FieldExtension.TensorProduct.reduced K L K1 :=
  (Ideal.Quotient.mkₐ A _).comp
    ((Algebra.TensorProduct.includeRight : K1 →ₐ[K] L ⊗[K] K1).restrictScalars A)

/-- The induced map from the integral closure of `A` in `K₁` to the integral closure of `A` in
the reduced tensor-product base change. -/
@[stacks 09EM "integral-closure map into reduced base change"]
abbrev sourceMap :
    integralClosure A K1 →ₐ[A] FieldExtension.TensorProduct.reduced K L K1 :=
  (integralClosure A (FieldExtension.TensorProduct.reduced K L K1)).val.comp
    rightFactor.mapIntegralClosure

end Core

section RawReduced

variable {B : Type v} {K : Type w} {L : Type x} {K1 : Type y}
variable [CommRing B]
variable [Field K] [Field L] [Field K1]
variable [Algebra B L] [Algebra K L] [Algebra K K1]

/-- The integral closures in the raw and reduced tensor products are canonically equivalent when
the finite base-change field is separable.  This is the normalization bridge used to move between
source-facing tensor products and the reduced branch model. -/
@[stacks 09EM "raw-to-reduced integral-closure equivalence", stacks 09EY
  "raw-to-reduced integral-closure equivalence"]
noncomputable def rawReducedEquiv [FiniteDimensional K K1] [Algebra.IsSeparable K K1] :
    integralClosure B (L ⊗[K] K1) ≃ₐ[B]
      integralClosure B (FieldExtension.TensorProduct.reduced K L K1) :=
  (AlgEquiv.restrictScalars B
    (FieldExtension.TensorProduct.tensorEquivReduced (K := K) (L := L) (K1 := K1))).mapIntegralClosure

end RawReduced

section RawTower

variable {B : Type u} {C : Type v} {K : Type w} {L : Type x} {M : Type y} {K1 : Type z}
variable [CommRing B] [CommRing C] [Algebra B C]
variable [Field K] [Field L] [Field M] [Field K1]
variable [Algebra B L] [Algebra B M] [Algebra C M]
variable [Algebra K L] [Algebra K M] [Algebra K K1] [Algebra L M]
variable [IsScalarTower B C M] [IsScalarTower B L M] [IsScalarTower K L M]

/-- The ambient map underlying the second raw integral-closure comparison. -/
@[stacks 09EY "ambient map for the raw integral-closure tower"]
def ambientTowerMap :
    integralClosure B (L ⊗[K] K1) →ₐ[B] M ⊗[K] K1 :=
  (integralClosure B (M ⊗[K] K1)).val.comp
    ((FieldExtension.TensorProduct.baseChangeMap
      (K := K) (L := L) (M := M) (K1 := K1)).restrictScalars B).mapIntegralClosure

end RawTower

section Comparison

variable {A : Type u} {B : Type v} {K : Type w} {L : Type x} {K1 : Type y}
variable [CommRing A] [CommRing B] [Algebra A B]
variable [Field K] [Algebra A K]
variable [Field L] [Algebra A L] [Algebra B L] [Algebra K L]
variable [IsScalarTower A B L] [IsScalarTower A K L]
variable [Field K1] [Algebra A K1] [Algebra K K1] [IsScalarTower A K K1]

end Comparison

section RawComparison

variable {A : Type u} {B : Type v} {K : Type w} {L : Type x} {K1 : Type y}
variable [CommRing A] [CommRing B] [Algebra A B]
variable [Field K] [Algebra A K]
variable [Field L] [Algebra A L] [Algebra B L] [Algebra K L]
variable [IsScalarTower A B L] [IsScalarTower A K L]
variable [Field K1] [Algebra A K1] [Algebra K K1] [IsScalarTower A K K1]

/-- The right tensor-factor map from `K₁` to the raw tensor product, viewed over `A`. -/
@[stacks 09EY "right tensor factor in a raw tensor-product base change"]
abbrev rawRightFactor : K1 →ₐ[A] L ⊗[K] K1 :=
  (Algebra.TensorProduct.includeRight : K1 →ₐ[K] L ⊗[K] K1).restrictScalars A

/-- The ambient map from the source integral closure to the raw tensor product. -/
@[stacks 09EY "ambient source map into a raw tensor-product base change"]
abbrev rawAmbientMap : integralClosure A K1 →ₐ[A] L ⊗[K] K1 :=
  (integralClosure A (L ⊗[K] K1)).val.comp rawRightFactor.mapIntegralClosure

end RawComparison

end integralClosure.BaseChange

namespace DVR.BaseChange

namespace Branch

variable {A : Type u} {B : Type v} {K : Type w} {L : Type x} {K1 : Type y}
variable [CommRing A] [CommRing B] [Algebra A B]
variable [Field K] [Algebra A K]
variable [Field L] [Algebra A L] [Algebra B L] [Algebra K L]
variable [IsScalarTower A B L] [IsScalarTower A K L]
variable [Field K1] [Algebra A K1] [Algebra K K1] [IsScalarTower A K K1]

end Branch

end DVR.BaseChange

namespace DVR.BaseChange

section Spectrum

variable {A : Type u} {B : Type v} {K : Type w} {L : Type x} {K1 : Type y}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
variable [Algebra A B] [IsExtensionOfDiscreteValuationRings A B]
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field L] [Algebra A L] [Algebra B L] [Algebra K L]
variable [IsScalarTower A B L] [IsScalarTower A K L] [IsFractionRing B L]
variable [Field K1] [Algebra A K1] [Algebra K K1] [IsScalarTower A K K1]

end Spectrum

end DVR.BaseChange

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DiscreteValuationRing.Extension.BaseChange
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.IntegralClosure
public import ReasLib.RingTheory.Henselian.IntegralClosure.PrimeFiber
public import ReasLib.RingTheory.Ideal.LocallyNilpotent
public import ReasLib.RingTheory.LocalRing.Product
public import ReasLib.RingTheory.Normal.Nagata
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Normalization consequences of DVR base change

This module owns the finite, Henselian, purely inseparable, separable, and Nagata consequences of
the integral-closure comparison map.  The reduced tensor product is kept as a ring; a field or DVR
appears only after the corresponding branch or factor is selected.

@stack 09EM
-/

open Ideal IsLocalRing
open scoped TensorProduct

universe u v w x y z

namespace integralClosure.BaseChange

section TensorComparison

variable {A : Type u} {B : Type v} {K : Type w} {L : Type x} {K1 : Type y}
variable [CommRing A] [CommRing B] [Algebra A B]
variable [Field K] [Algebra A K]
variable [Field L] [Algebra A L] [Algebra B L] [Algebra K L]
variable [IsScalarTower A B L] [IsScalarTower A K L]
variable [Field K1] [Algebra A K1] [Algebra K K1] [IsScalarTower A K K1]

-- Proof strategy: unfold `tensorMap`, evaluate `Algebra.TensorProduct.comm` on the pure tensor,
-- apply the defining rule for `IsScalarTower.toAlgHom.liftEquiv`, and finish with
-- `integralClosure.BaseChange.map_apply` on the right factor.

end TensorComparison

section FactorComparison

variable {B : Type u} {C : Type v} {L : Type w} {M : Type x} {F : Type y}
variable [CommRing B] [CommRing C] [Algebra B C]
variable [Field L] [Algebra B L]
variable [Field M] [Algebra B M] [Algebra C M] [Algebra L M]
variable [IsScalarTower B C M] [IsScalarTower B L M]
variable [Field F] [Algebra B F] [Algebra L F] [IsScalarTower B L F]

-- Proof strategy: unfold `factorMap`, rewrite `AlgHom.comp_apply`, and use the right-factor
-- specialization of `tensorMap_tmul`; coercion to the reduced tensor product removes the
-- integral-closure subtype wrapper.

end FactorComparison

end integralClosure.BaseChange

namespace DVR.BaseChange

section FactorBranch

variable {B : Type u} {C : Type v} {K : Type w} {L : Type x} {M : Type y} {K1 : Type z}
variable [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
variable [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
variable [Algebra B C] [IsExtensionOfDiscreteValuationRings B C]
variable [Field K] [Field L] [Algebra K L]
variable [Field M] [Algebra B L] [Algebra B M] [Algebra C M] [Algebra L M]
variable [IsFractionRing B L] [IsFractionRing C M]
variable [IsScalarTower B C M] [IsScalarTower B L M]
variable [Field K1] [Algebra K K1] [FiniteDimensional K K1]

-- Proof strategy: unfold `branchMap` under the displayed quotient-field and scalar-tower pins,
-- then apply `integralClosure.BaseChange.factorMap_apply` for the selected maximal factor.

end FactorBranch

section DVRComparison

variable {A : Type u} {B : Type v} {K : Type w} {L : Type x} {K1 : Type y}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
variable [Algebra A B] [IsExtensionOfDiscreteValuationRings A B]
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field L] [Algebra A L] [Algebra B L] [Algebra K L]
variable [IsScalarTower A B L] [IsScalarTower A K L] [IsFractionRing B L]
variable [Field K1] [Algebra A K1] [Algebra K K1] [IsScalarTower A K K1]

-- Proof strategy: view the target integral closure as integral over `B`, install the algebra tower
-- `B -> B ⊗[A] integralClosure A K1 -> integralClosure B (reduced K L K1)`, and apply
-- `IsIntegral.tower_top` elementwise through the explicit tensor comparison map.

-- Proof strategy: compose the tensor comparison with the inclusion into the reduced generic
-- fiber.  A kernel element maps into the nilradical of the raw tensor product, and injectivity of
-- the raw generic-fiber tensor map pulls its nilpotence back to the source.

-- Proof strategy: compare the map with the raw generic-fiber tensor map, identify vanishing after
-- reduction with `tensorMap_kernel_isLocallyNilpotent`.  Finite-dimensionality makes the source
-- tensor algebra Noetherian, so the finitely generated kernel is nilpotent by
-- `Ideal.FG.isNilpotent_of_le_locallyNilpotent`.

end DVRComparison

section SourceFinite

variable {A : Type u} {K : Type w} {K1 : Type y}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field K1] [Algebra A K1] [Algebra K K1] [IsScalarTower A K K1]

-- Proof strategy: compare the chosen fraction field `K` with `FractionRing A`, transport
-- finite-dimensionality to the canonical fraction-ring action, and apply
-- `integralClosure.isDedekindDomain` to the finite extension.

-- Proof strategy: transport the `K`-action to `FractionRing A` and apply
-- `integralClosure.moduleFinite_of_fractionField`, using finite-dimensionality and separability.

-- Proof strategy: derive `IsN2Ring A` from `NagataRing A`, transport the finite extension from
-- `K` to `FractionRing A`, and apply `IsN2Ring.integralClosure_finite_of_finiteDimensional`.

-- Proof strategy: use pure inseparability to show the integral closure is a valuation ring with
-- fraction field `K1`; combine this with the finite-extension Noetherian/Dedekind property and
-- package the resulting domain and DVR instances as the requested witnesses.

end SourceFinite

section TargetFinite

variable {B : Type v} {K : Type w} {L : Type x} {K1 : Type y}
variable [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
variable [Field K] [Field L] [Algebra B L] [Algebra K L] [IsFractionRing B L]
variable [Field K1] [Algebra K K1] [FiniteDimensional K K1]

-- Proof strategy: use `FieldExtension.TensorProduct.reduced_finiteProductOfFields`, identify the
-- target integral closure factorwise, apply `IsIntegralClosure.isDedekindDomain` to every finite
-- field factor, and transport the product result to `IsDedekindRing`.

-- Proof strategy: refine the finite field-factor decomposition of the reduced tensor product by
-- taking the integral closure of `B` in each factor, then assemble the factorwise algebra
-- equivalences with `RingProduct.Decomposition.Finite.ofAlgEquiv`.

-- Proof strategy: transport `q` through `targetFiniteProductOfDedekindDomains` to its unique
-- Dedekind-domain factor and use
-- `IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain`; return the induced domain
-- instance together with the DVR structure.

-- Proof strategy: use `reduced_finiteProductOfSeparableFields`; each factor integral closure is
-- finite over `B` by `IsIntegralClosure.finite`, and finite products preserve module finiteness.

-- Proof strategy: decompose the reduced tensor product into its finite field factors, apply the
-- `IsN2Ring` consequence of `NagataRing B` to each finite factor, and transport module finiteness
-- across the finite-product normalization equivalence.

-- Proof strategy: show that reduced base change by the finite purely inseparable extension has a
-- single field factor, identify the target with the corresponding integral closure, and combine
-- its valuation-ring and finite Noetherian properties to construct the domain and DVR witnesses.

end TargetFinite

section Henselian

variable {A : Type u} {B : Type v} {K : Type w} {L : Type x} {K1 : Type y}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
variable [Algebra A B] [IsExtensionOfDiscreteValuationRings A B]
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field L] [Algebra A L] [Algebra B L] [Algebra K L]
variable [IsScalarTower A B L] [IsScalarTower A K L] [IsFractionRing B L]
variable [Field K1] [Algebra A K1] [Algebra K K1] [IsScalarTower A K K1]

-- Proof strategy: use the canonical Henselian-local structure on the integral closure together
-- with `sourceIsDedekindDomain`; a local Dedekind domain that is not a field is a DVR by the
-- localization-at-its-maximal-ideal characterization.

-- Proof strategy: obtain existence from `DVR.BaseChange.spectrum_comap_surjective`; decompose the
-- reduced generic fiber into field factors, apply
-- `integralClosure.Henselian.primesOver_eq_singleton` in the selected factor, and transport the
-- resulting uniqueness through the target normalization product equivalence.

end Henselian

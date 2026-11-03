/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DiscreteValuationRing.Extension.BaseChange
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Ramification
public import ReasLib.RingTheory.Smooth.Adic
public import ReasLib.FieldTheory.Separable.Generated.Properties
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.OreLocalization.Ring
import ReasLib.RingTheory.DiscreteValuationRing.Extension.BaseChange.Normalization
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Weak and formal-smooth solutions for DVR extensions

The predicates in this file quantify over the canonical maximal branches of the reduced tensor
product. The branch algebra and its DVR instances are reusable objects, so source-facing Chapter
15 definitions can import this module without owning local notation or local instances.

@stack 09EN
@stack 09EM
-/

open scoped TensorProduct
open IsExtensionOfDiscreteValuationRings
open IsLocalRing
open FieldExtension.TensorProduct

universe u v w x y z

section

variable {A : Type u} {B : Type v} {K : Type w} {L : Type x} {K1 : Type y}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
variable [Algebra A B] [IsExtensionOfDiscreteValuationRings A B]
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field L] [Algebra A L] [Algebra B L] [Algebra K L]
variable [IsScalarTower A B L] [IsScalarTower A K L] [IsFractionRing B L]
variable [Field K1] [Algebra A K1] [Algebra K K1] [IsScalarTower A K K1]

namespace DVR.BaseChange.Branch

/- Mathlib intentionally keeps `Localization.AtPrime.algebraOfLiesOver` explicit because a global
instance would create localization diamonds.  The same issue occurs for a branch map, so this
canonical structure is a named support owner and is installed only while defining branch predicates. -/

/- The map equality is stated with the named algebra installed only in this theorem. -/

-- Proof strategy: unfold `localAlgebra`; `RingHom.toAlgebra` has the original ring homomorphism
-- as its algebra map, so the equality is definitional after the displayed instance pin.

section DVR

/- A selected branch is a localization of the reduced tensor-product algebra; the field/DVR
structures below are supplied only after the finite-dimensional hypotheses are present. -/
/- The instances are branch-local support facts, not facts about the unreduced tensor product. -/

-- Proof strategy: apply `integralClosure.BaseChange.targetLocalizationIsDVR` to `d.target` and
-- project the domain witness for its localization.

-- Proof strategy: install `integralClosure.BaseChange.sourceIsDedekindDomain`, show the selected
-- maximal ideal is nonzero by contraction to the source DVR maximal ideal, and apply
-- `IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain`.

-- Proof strategy: apply `integralClosure.BaseChange.targetLocalizationIsDVR` at `d.target` and
-- use its DVR witness after fixing the accompanying domain instance.

-- Proof strategy: construct `IsExtensionOfDiscreteValuationRings` from
-- `Localization.isLocalHom_localRingHom` and injectivity of localization at the prime target;
-- rewrite the algebra map with `localAlgebra_map_eq`.

end DVR

end DVR.BaseChange.Branch

end

section SourcePredicates

variable {A : Type u} {B : Type v} {K : Type w} {L : Type x} {K1 : Type y}
variable [CommRing A] [CommRing B] [Algebra A B]
variable [Field K] [Algebra A K]
variable [Field L] [Algebra A L] [Algebra B L] [Algebra K L]
variable [IsScalarTower A B L] [IsScalarTower A K L]
variable [Field K1] [Algebra A K1] [Algebra K K1] [IsScalarTower A K K1]

end SourcePredicates

namespace DVR.BaseChange

section FactorPredicates

variable {B : Type v} {C : Type w} {K : Type u} {L : Type x} {M : Type y} {K1 : Type z}
variable [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
variable [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
variable [Algebra B C] [IsExtensionOfDiscreteValuationRings B C]
variable [Field K] [Field L] [Algebra K L]
variable [Field M] [Algebra B L] [Algebra B M] [Algebra C M] [Algebra L M]
variable [IsFractionRing B L] [IsFractionRing C M]
variable [IsScalarTower B C M] [IsScalarTower B L M]
variable [Field K1] [Algebra K K1] [FiniteDimensional K K1]

end FactorPredicates

end DVR.BaseChange

section SourceSpecifications

variable {A : Type u} {B : Type v} {K : Type w} {L : Type x} {K1 : Type y}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
variable [Algebra A B] [IsExtensionOfDiscreteValuationRings A B]
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field L] [Algebra A L] [Algebra B L] [Algebra K L]
variable [IsScalarTower A B L] [IsScalarTower A K L] [IsFractionRing B L]
variable [Field K1] [Algebra A K1] [Algebra K K1] [IsScalarTower A K K1]

namespace IsWeakSolutionFor

variable (A) (B) (K) (L) (K1)

-- Proof strategy: apply `h` to `b.source` and `b.target`, then identify the reconstructed
-- `Branch.ofIdeals` with `b` using `DVR.BaseChange.Branch.ext`.

-- Proof strategy: unfold `IsWeakSolutionFor`; the right-hand side is its defining ideal-pair
-- quantification, with only namespace projections normalized.

-- Proof strategy: rewrite with `iff_forall_ideals`, unfold `Branch.IsWeakSolution`, install the
-- named `localAlgebra` and `localExtension`, then apply
-- `IsExtensionOfDiscreteValuationRings.weaklyUnramified_iff_map_maximalIdeal` and
-- `Branch.localAlgebra_map_eq`.

-- Proof strategy: use `iff_map_maximalIdeal` in one direction; for the converse specialize the
-- branch quantifier to `Branch.ofIdeals`, while `Branch.ext` identifies every bundled branch with
-- the one reconstructed from its source and target ideals.

end IsWeakSolutionFor

namespace IsSolutionFor

variable (A) (B) (K) (L) (K1)

-- Proof strategy: specialize `h` to `b.source` and `b.target`, and rewrite the reconstructed
-- ideal-pair branch to `b` with `DVR.BaseChange.Branch.ext`.

-- Proof strategy: unfold `IsSolutionFor`; its definition is exactly the displayed quantification
-- over maximal ideal pairs and the canonical `Branch.ofIdeals` formal-smoothness predicate.

end IsSolutionFor

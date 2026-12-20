/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.SeparableClosure
public import ReasLib.AlgebraicGeometry.Scheme.FunctionField.Affine
public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.UnramifiedExtension
public import ReasLib.RingTheory.Ideal.Inertia
public import Mathlib.RingTheory.Invariant.Galois
public import ReasLib.Algebra.Group.Action.Stabilizer
public import ReasLib.RingTheory.LocalRing.ResidueField.LiesOver
public import ReasLib.Topology.Category.ProfiniteGrp.InertiaDiagram

/-!
# Integral-closure maps for inertia diagrams

For a local domain, this module equips the separable closure of the function field
of its spectrum with an algebra structure over the domain. In a Galois extension of
the fraction field, it gives the residue field at a maximal ideal of the integral
closure an algebra structure over the base residue field when the ideal lies over the
base maximal ideal. It also provides the Galois restriction homomorphism to a normal
intermediate field.
-/

@[expose] public section

open scoped Pointwise
open AlgebraicGeometry AlgebraicGeometry.Scheme.FunctionFieldExtension
open CategoryTheory EtaleFundamentalGroup Ideal InfiniteGalois
open IsLocalRing

universe u

namespace integralClosure

variable {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
variable [IsIntegral (Spec (CommRingCat.of A))]

/-- The scalar action of `A` on the separable closure of the function field of `Spec A`. -/
noncomputable instance algebraSeparableClosure :
    Algebra A (SeparableClosure (Spec (CommRingCat.of A)).functionField) :=
  RingHom.toAlgebra
    ((algebraMap (Spec (CommRingCat.of A)).functionField
        (SeparableClosure (Spec (CommRingCat.of A)).functionField)).comp
      (algebraMap A (Spec (CommRingCat.of A)).functionField))

variable (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]
variable {Ksep : Type u} [Field Ksep] [Algebra A Ksep] [Algebra K Ksep]
  [IsScalarTower A K Ksep] [IsGalois K Ksep]

/-- The residue field of a maximal integral-closure ideal is an algebra over the base residue field. -/
noncomputable instance instAlgebra_residueField
    (m : Ideal (integralClosure A Ksep)) [m.IsMaximal]
    [m.LiesOver (maximalIdeal A)] :
    Algebra (maximalIdeal A).ResidueField m.ResidueField :=
  Ideal.ResidueField.algebraOfLiesOver (maximalIdeal A) m

end integralClosure

namespace EtaleFundamentalGroup

open integralClosure

variable {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
variable (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]
variable {Ksep : Type u} [Field Ksep] [Algebra A Ksep] [Algebra K Ksep]
  [IsScalarTower A K Ksep] [IsGalois K Ksep]

/-- Restriction from the full Galois group to a normal intermediate field. -/
noncomputable def restrictUnramifiedHom (M : IntermediateField K Ksep) [Normal K M] :
    (Ksep ≃ₐ[K] Ksep) →* Gal(M/K) :=
  AlgEquiv.restrictNormalHom M

end EtaleFundamentalGroup

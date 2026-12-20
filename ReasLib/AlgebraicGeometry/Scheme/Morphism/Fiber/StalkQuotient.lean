/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.TensorProduct.Quotient
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Stalk

/-!
# Local rings of scheme-theoretic fibres

The stalk of a scheme-theoretic fibre at the distinguished point determined by a
source point is canonically isomorphic to the quotient of the source stalk by
the extended maximal ideal of the target stalk, and to the residue-field tensor
product.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The extended maximal ideal `𝔪_{f(x)} 𝒪_{X, x}` of the source stalk. -/
abbrev sourceStalkBaseMaximalIdeal {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    Ideal (X.presheaf.stalk x) :=
  (maximalIdeal (S.presheaf.stalk (f x))).map (f.stalkMap x).hom

/-- The quotient `𝒪_{X, x} / 𝔪_{f(x)} 𝒪_{X, x}`. -/
abbrev sourceStalkQuotient {X S : Scheme.{u}} (f : X ⟶ S) (x : X) : Type u :=
  X.presheaf.stalk x ⧸ sourceStalkBaseMaximalIdeal f x

/-- The quotient `𝒪_{X, x} / 𝔪_{f(x)} 𝒪_{X, x}` is a local ring. -/
noncomputable instance instIsLocalRing_sourceStalkQuotient
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    IsLocalRing (sourceStalkQuotient f x) :=
  @IsLocalRing.of_surjective' _ _ _ _ _
    (Ideal.Quotient.nontrivial_iff.mpr
      (IsLocalRing.map_maximalIdeal_lt_top (f.stalkMap x).hom).ne)
    (Ideal.Quotient.mk (sourceStalkBaseMaximalIdeal f x))
    (Ideal.Quotient.mk_surjective)

/-- The tensor product `𝒪_{X, x} ⊗_{𝒪_{S, f(x)}} κ(f(x))`. -/
abbrev sourceStalkTensorResidueField {X S : Scheme.{u}} (f : X ⟶ S) (x : X) : Type u :=
  X.presheaf.stalk x ⊗[S.presheaf.stalk (f x)] S.residueField (f x)

/-- The morphism `Spec(𝒪_{X, x} / 𝔪_{f(x)} 𝒪_{X, x}) ⟶ X` induced by the
quotient of the source stalk. -/
noncomputable def fromSpecSourceStalkQuotient {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    Spec (CommRingCat.of (sourceStalkQuotient f x)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (sourceStalkBaseMaximalIdeal f x))) ≫
    X.fromSpecStalk x

/-- The quotient `𝒪_{X, x} / 𝔪_{f(x)} 𝒪_{X, x}` is isomorphic to the
residue-field tensor product `𝒪_{X, x} ⊗_{𝒪_{S, f(x)}} κ(f(x))`. -/
noncomputable def sourceStalkQuotientEquivTensor {X S : Scheme.{u}} (f : X ⟶ S)
    (x : X) :
    sourceStalkQuotient f x ≃+* sourceStalkTensorResidueField f x :=
  (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (X.presheaf.stalk x)
      (maximalIdeal (S.presheaf.stalk (f x)))).toRingEquiv

end AlgebraicGeometry.Scheme.Hom

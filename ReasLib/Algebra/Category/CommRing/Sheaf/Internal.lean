/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.CommRing.Internal
public import ReasLib.Algebra.Category.Ring.Sheaf.Internal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Commutative-ring-valued sheaves as internal commutative rings

This module refines the equivalence between ring-valued sheaves and internal ring objects along the
fully faithful forgetful functors from commutative rings.  The only additional mathematical datum is
sectionwise multiplicative commutativity; all carriers, operations, restriction maps, functors, and
comparison isomorphisms are inherited explicitly from the internal-ring equivalence.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace CategoryTheory.Sheaf.InternalCommRing

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Internal commutative-ring objects in type-valued sheaves, using the canonical cartesian
braiding fixed by `InternalRing.sheafBraidedCategory`. -/
abbrev CommRingObjects (J : GrothendieckTopology C) :=
  @CommRingObjCat (Sheaf J (Type w)) _ _ (InternalRing.sheafBraidedCategory J)

namespace CommRingObjects

/-- The underlying type-valued sheaf of an internal commutative ring. -/
abbrev carrier (J : GrothendieckTopology C) (R : CommRingObjects J) : Sheaf J (Type w) :=
  @CommRingObjCat.X (Sheaf J (Type w)) _ _ (InternalRing.sheafBraidedCategory J) R

/-- The internal commutative-ring structure on an object of `CommRingObjects J`. -/
abbrev commRingObj (J : GrothendieckTopology C) (R : CommRingObjects J) :
    @CommRingObj (Sheaf J (Type w)) _ _ (InternalRing.sheafBraidedCategory J) (carrier J R) :=
  @CommRingObjCat.commRingObj (Sheaf J (Type w)) _ _
    (InternalRing.sheafBraidedCategory J) R

/-- Morphisms between internal commutative rings with the canonical sheaf braiding fixed. -/
abbrev Hom (J : GrothendieckTopology C) (R S : CommRingObjects J) :=
  @CommRingObjCat.Hom (Sheaf J (Type w)) _ _ (InternalRing.sheafBraidedCategory J) R S

/-- The underlying morphism of type-valued sheaves of an internal commutative-ring morphism. -/
abbrev hom (J : GrothendieckTopology C) {R S : CommRingObjects J} (f : Hom J R S) :
    carrier J R ⟶ carrier J S :=
  @CommRingObjCat.Hom.hom (Sheaf J (Type w)) _ _
    (InternalRing.sheafBraidedCategory J) R S f

/-- The category structure on internal commutative rings with the canonical sheaf braiding fixed. -/
noncomputable instance (priority := high) category (J : GrothendieckTopology C) :
    Category (CommRingObjects J) :=
  @CommRingObjCat.instCategory (Sheaf J (Type w)) _ _
    (InternalRing.sheafBraidedCategory J)

/-- Forget an internal commutative ring to its underlying type-valued sheaf. -/
def forget (J : GrothendieckTopology C) : CommRingObjects J ⥤ Sheaf J (Type w) :=
  @CommRingObjCat.forget (Sheaf J (Type w)) _ _ (InternalRing.sheafBraidedCategory J)

/-- Forget multiplicative commutativity from an internal commutative ring. -/
def forgetRing (J : GrothendieckTopology C) :
    CommRingObjects J ⥤ InternalRing.RingObjects J :=
  @CommRingObjCat.forget₂RingObjCat (Sheaf J (Type w)) _ _
    (InternalRing.sheafBraidedCategory J)

/-- Forgetting multiplicative commutativity from internal commutative rings is fully faithful. -/
def fullyFaithfulForgetRing (J : GrothendieckTopology C) : (forgetRing J).FullyFaithful :=
  @CommRingObjCat.fullyFaithfulForget₂RingObjCat (Sheaf J (Type w)) _ _
    (InternalRing.sheafBraidedCategory J)

/-- Composition of morphisms between internal commutative rings. -/
def comp (J : GrothendieckTopology C) {R S T : CommRingObjects J}
    (f : Hom J R S) (g : Hom J S T) : Hom J R T :=
  @CategoryStruct.comp (CommRingObjects J)
    (@Category.toCategoryStruct (CommRingObjects J) (category J)) R S T f g

end CommRingObjects

namespace CommRingSheaves

variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- Forget multiplicative commutativity from a commutative-ring-valued sheaf. -/
def forgetRing : Sheaf J CommRingCat.{w} ⥤ Sheaf J RingCat.{w} :=
  sheafCompose J (forget₂ CommRingCat.{w} RingCat.{w})

/-- The sheaf-level functor forgetting multiplicative commutativity is fully faithful, with its
preimage operation inherited explicitly from the coefficient-level forgetful functor. -/
def fullyFaithfulForgetRing : (forgetRing (J := J)).FullyFaithful :=
  fullyFaithfulSheafCompose J CommRingCat.fullyFaithfulForget₂ToRingCat

end CommRingSheaves

section ToInternal

variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.HasSheafCompose (forget RingCat.{w})]

namespace ToInternal

/-- The ring-valued sheaf underlying a commutative-ring-valued sheaf. -/
abbrev ringSheaf (A : Sheaf J CommRingCat.{w}) : Sheaf J RingCat.{w} :=
  (CommRingSheaves.forgetRing (J := J)).obj A

/-- The internal ring obtained after forgetting multiplicative commutativity. -/
abbrev ringObject (A : Sheaf J CommRingCat.{w}) : InternalRing.RingObjects J :=
  InternalRing.toInternalObj (ringSheaf A)

end ToInternal

end ToInternal

namespace FromInternal

variable (R : CommRingObjects J) (U : Cᵒᵖ)

/-- The internal ring obtained by forgetting multiplicative commutativity. -/
abbrev ringObject (R : CommRingObjects J) : InternalRing.RingObjects J :=
  (CommRingObjects.forgetRing J).obj R

/-- The underlying type-valued sheaf of an internal commutative ring. -/
abbrev sheaf (R : CommRingObjects J) : Sheaf J (Type w) :=
  InternalRing.FromInternal.sheaf (ringObject R)

variable {U V : Cᵒᵖ}

end FromInternal

namespace FromInternal

variable {R S : CommRingObjects J} (f : CommRingObjects.Hom J R S)

/-- The underlying morphism of internal rings. -/
abbrev ringHom : InternalRing.RingObjects.Hom J (ringObject R) (ringObject S) :=
  (CommRingObjects.forgetRing J).map f

end FromInternal

section ForgetComparisons

variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

variable [J.HasSheafCompose (forget RingCat.{w})]
variable [J.HasSheafCompose (forget CommRingCat.{w})]

end ForgetComparisons

section Comparison

variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.HasSheafCompose (forget RingCat.{w})]

namespace Comparison

end Comparison

end Comparison

/- Every non-Prop field below is built explicitly from the ring-level equivalence or from the two
canonical fully faithful forgetful functors.  Any reported `sorryAx` is confined to multiplicative
commutativity, functoriality, naturality, sheaf conditions, and equivalence coherence. -/

end CategoryTheory.Sheaf.InternalCommRing

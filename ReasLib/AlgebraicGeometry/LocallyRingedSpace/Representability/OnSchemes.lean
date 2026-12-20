/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import ReasLib.CategoryTheory.Subfunctor.Precomp
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Restriction of locally-ringed-space functors to schemes

This leaf records the canonical restriction along
`Scheme.forgetToLocallyRingedSpace`, including its objectwise computations and
the transfer of representations by a scheme.
-/

@[expose] public section

open AlgebraicGeometry Opposite

universe u v

namespace CategoryTheory.Functor

/-- The explicit data that a locally-ringed-space functor is represented by the underlying
locally ringed space of a specified scheme. -/
@[stacks 01JK "representation by a specified scheme"]
abbrev RepresentableByScheme (F : LocallyRingedSpace.{u}ᵒᵖ ⥤ Type v)
    (X : Scheme.{u}) :=
  F.RepresentableBy X.toLocallyRingedSpace

/-- A contravariant set-valued functor on locally ringed spaces is represented by a scheme when
it has a representing object in the essential image of `Scheme.forgetToLocallyRingedSpace`. -/
@[stacks 01JK "representability by a scheme"]
def IsRepresentableByScheme (F : LocallyRingedSpace.{u}ᵒᵖ ⥤ Type v) : Prop :=
  ∃ X : Scheme.{u}, Nonempty (F.RepresentableByScheme X)

/-- Restrict a contravariant set-valued functor on locally ringed spaces to schemes along the
canonical forgetful functor. -/
@[stacks 01JK "restriction to schemes"]
def onSchemes (F : LocallyRingedSpace.{u}ᵒᵖ ⥤ Type v) : Scheme.{u}ᵒᵖ ⥤ Type v :=
  Scheme.forgetToLocallyRingedSpace.op ⋙ F

namespace IsRepresentableByScheme

variable {F : LocallyRingedSpace.{u}ᵒᵖ ⥤ Type v}

/-- A chosen scheme representing a functor known to be representable by a scheme. -/
@[stacks 01JK "representing scheme"]
noncomputable def representingScheme (hF : F.IsRepresentableByScheme) : Scheme.{u} :=
  hF.choose

/-- The explicit representation carried by `representingScheme`. -/
@[stacks 01JK "representation carried by the representing scheme"]
noncomputable def representableBy (hF : F.IsRepresentableByScheme) :
    F.RepresentableByScheme hF.representingScheme :=
  hF.choose_spec.some

/-- In the hom-valued universe, the representation is the usual Yoneda isomorphism. -/
@[stacks 01JK "Yoneda isomorphism of a representing scheme"]
noncomputable abbrev yonedaIso
    {F : LocallyRingedSpace.{u}ᵒᵖ ⥤ Type u}
    (hF : F.IsRepresentableByScheme) :
    yoneda.obj hF.representingScheme.toLocallyRingedSpace ≅ F :=
  hF.representableBy.toIso

/-- The chosen representing scheme is canonically isomorphic to any other scheme carrying a
representation of the same functor. -/
@[stacks 01JK "uniqueness isomorphism of representing schemes"]
noncomputable def representingIso (hF : F.IsRepresentableByScheme) {X : Scheme.{u}}
    (hX : F.RepresentableByScheme X) : hF.representingScheme ≅ X :=
  Scheme.fullyFaithfulForgetToLocallyRingedSpace.preimageIso
    (hF.representableBy.uniqueUpToIso hX)

end IsRepresentableByScheme

namespace RepresentableByScheme

variable {F : LocallyRingedSpace.{u}ᵒᵖ ⥤ Type v} {X : Scheme.{u}}

end RepresentableByScheme

end CategoryTheory.Functor

namespace CategoryTheory.Subfunctor

open AlgebraicGeometry

/-- A subfunctor is represented by a scheme when its associated set-valued functor is represented
by a scheme. -/
@[stacks 01JK "subfunctor representability by a scheme"]
def IsRepresentableByScheme {F : LocallyRingedSpace.{u}ᵒᵖ ⥤ Type v}
    (H : Subfunctor F) : Prop :=
  H.toFunctor.IsRepresentableByScheme

/-- Restrict a subfunctor on locally ringed spaces to schemes along
`Scheme.forgetToLocallyRingedSpace`. -/
@[stacks 01JK "restriction of a subfunctor to schemes"]
abbrev onSchemes {F : LocallyRingedSpace.{u}ᵒᵖ ⥤ Type v} (H : Subfunctor F) :
    Subfunctor F.onSchemes :=
  H.precomp Scheme.forgetToLocallyRingedSpace.op

end CategoryTheory.Subfunctor

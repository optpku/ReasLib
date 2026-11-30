/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.Equivalence
public import ReasLib.CategoryTheory.Inertia.Category
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Relative inertia

For a functor `F : S ⥤ S'`, `RelativeInertia F` is the subcategory of `Inertia S`
whose chosen automorphism maps to the identity under `F`.
-/

open CategoryTheory

universe uC vC uS vS uS' vS'

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]
variable {S' : Type uS'} [Category.{vS'} S']

/- Axiom audit: `#print axioms` on `RelativeInertia.toInertiaFunctor`,
`RelativeInertia.identitySection.obj`, `RelativeInertia.identitySection.map`, and
`RelativeInertia.map` reports `sorryAx` only through Prop-valued intertwining, category, functor,
and kernel laws; no non-Prop witness is supplied by `sorry`. -/

/- `RelativeInertia F` is the full subcategory of `Inertia S` cut out by the kernel condition
`F.mapAut X.obj X.aut = 1`. The kernel subtype has named projections `.obj` and `.aut`,
while its category is induced from the generic inertia category below;
there is no second implementation of intertwiners or category laws.

The later `BasedCategory.PseudoPullback` constructions are semantic models in `Cat/C`, not the
definition of relative inertia. Source, target, and base categories therefore retain independent
object and morphism universes until those explicit pseudo-pullback specializations.

The defining square for a morphism is

```
             φ
  x ─────────────────▶ y
  │                     │
 α│                     │β
  ▼                     ▼
  x ─────────────────▶ y
             φ
```

with equation `α.hom ≫ φ = φ ≫ β.hom`. -/

/-- An object of the relative inertia of `F : S ⥤ S'` is an inertia object whose automorphism
maps to the neutral automorphism under `F`. -/
@[stacks 034I "abstract relative inertia category"]
def RelativeInertia (F : S ⥤ S') :=
  { X : Inertia S // F.mapAut X.obj X.aut = 1 }

/-- Construct a relative-inertia object from an inertia object satisfying the kernel condition. -/
def RelativeInertia.mk {F : S ⥤ S'} (toInertia : Inertia S)
    (mapAut_eq_one : F.mapAut toInertia.obj toInertia.aut = 1) : RelativeInertia F :=
  ⟨toInertia, mapAut_eq_one⟩

/-- The underlying inertia object. -/
abbrev RelativeInertia.toInertia {F : S ⥤ S'} (X : RelativeInertia F) : Inertia S := X.1

/-- The underlying object of relative inertia. -/
abbrev RelativeInertia.obj {F : S ⥤ S'} (X : RelativeInertia F) : S := X.toInertia.obj

/-- The chosen automorphism of a relative-inertia object. -/
abbrev RelativeInertia.aut {F : S ⥤ S'} (X : RelativeInertia F) : Aut X.obj :=
  X.toInertia.aut

/-- The chosen automorphism has neutral image. -/
theorem RelativeInertia.mapAut_eq_one {F : S ⥤ S'} (X : RelativeInertia F) :
    F.mapAut X.obj X.aut = 1 := X.2

attribute [stacks 034I "relative inertia underlying inertia field"] RelativeInertia.toInertia
attribute [stacks 034I "relative inertia kernel field"] RelativeInertia.mapAut_eq_one

/- Proof strategy: apply congruence to the `Iso.hom` projection of `X.mapAut_eq_one`, then unfold
`Functor.mapAut` and the neutral element of `Aut`. -/

variable (F : S ⥤ S')
section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-- The relative-inertia category is the full category induced from `Inertia S` by forgetting the
kernel proof. -/
instance RelativeInertia.category : Category (RelativeInertia F) :=
  inferInstanceAs
    (Category (InducedCategory (Inertia S) RelativeInertia.toInertia))

attribute [stacks 034I "relative inertia induced category"] RelativeInertia.category

/-- Build a relative-inertia morphism from an underlying arrow and its intertwining equation. -/
@[stacks 034I "construct a relative-inertia morphism"]
def RelativeInertia.homMk {X Y : RelativeInertia F} (f : X.obj ⟶ Y.obj)
    (naturality : X.aut.asIso.hom ≫ f = f ≫ Y.aut.asIso.hom) : X ⟶ Y :=
  InducedCategory.homMk (Inertia.homMk f naturality)

/-- The underlying arrow of a relative-inertia morphism. This transparent view hides only the
induced-category implementation layer. -/
@[stacks 034I "relative inertia underlying-arrow projection"]
abbrev RelativeInertia.hom {F : S ⥤ S'} {X Y : RelativeInertia F}
    (f : X ⟶ Y) : X.obj ⟶ Y.obj :=
  Inertia.hom f.hom

/-- Package an ambient isomorphism compatible with the chosen automorphisms as an isomorphism
of relative-inertia objects. The relative kernel proofs are inherited object properties and add
no new isomorphism data. -/
@[stacks 034I "construct a relative-inertia isomorphism"]
def RelativeInertia.isoMk {X Y : RelativeInertia F}
    (e : X.obj ≅ Y.obj)
    (naturality : X.aut.asIso.hom ≫ e.hom = e.hom ≫ Y.aut.asIso.hom) :
    X ≅ Y :=
  InducedCategory.isoMk (Inertia.isoMk e naturality)

/-- Forget only the relative kernel condition, retaining the inertia object. -/
@[stacks 034I "relative inertia to absolute inertia"]
def RelativeInertia.toInertiaFunctor : RelativeInertia F ⥤ Inertia S :=
  inducedFunctor RelativeInertia.toInertia

/-- Forget the automorphism from a relative-inertia object. -/
@[stacks 042H "abstract relative-inertia forgetful functor"]
def RelativeInertia.forget : RelativeInertia F ⥤ S :=
  RelativeInertia.toInertiaFunctor F ⋙ Inertia.forget S

/-- Project relative inertia to any category receiving the source category. -/
@[stacks 034I "abstract relative-inertia projection"]
def RelativeInertia.projection (p : S ⥤ C) : RelativeInertia F ⥤ C :=
  RelativeInertia.forget F ⋙ p

/- Proof strategy: use the monoid-homomorphism law `map_one`. -/

/- Proof strategy: apply `RelativeInertia.hom_ext`; both underlying arrows are identities. -/

/- Proof strategy: apply `RelativeInertia.hom_ext`; the underlying arrows agree definitionally. -/

/- Proof strategy: apply functor extensionality; both object and morphism maps are identities. -/

/- Proof strategy: unfold `RelativeInertia.identitySection`. -/

namespace RelativeInertia.forget

/- Proof strategy: use `RelativeInertia.identitySection F` as a quasi-inverse. Faithfulness of
`F` identifies every selected kernel automorphism with the identity, giving the remaining
objectwise isomorphism. -/

end RelativeInertia.forget

/- Proof strategy: apply `Aut.ext`, use naturality of `τ` on `X.aut.asIso.hom`, and finish with the
hom-level bridge `X.mapAut_hom`. -/

/- Proof strategy: apply `RelativeInertia.hom_ext` and use `G.map_id`. -/

/- Proof strategy: apply `RelativeInertia.hom_ext` and use `G.map_comp`. -/

end

/- Proof strategy: unfold the object component of `RelativeInertia.map`. -/

/- Proof strategy: unfold the object component of `RelativeInertia.map`. -/

/- Proof strategy: unfold the morphism component of `RelativeInertia.map`. -/

variable (p : S ⥤ C)
variable {p}
variable (p' : S' ⥤ C)

/- Proof strategy: apply `p'.map` to `X.mapAut_hom` and transport across `comm`. -/

end CategoryTheory

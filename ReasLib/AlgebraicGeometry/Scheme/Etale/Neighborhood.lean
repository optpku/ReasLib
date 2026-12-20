/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Functor.TypeValuedFlat
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.CategoryTheory.CategoryOfElements.Section

/-!
# Étale neighbourhoods of a point

An étale neighbourhood of a point of a scheme is an étale scheme over the base
together with a chosen point lying over the given point. These neighbourhoods form
the category of elements of the functor taking an étale scheme to the set of
points over the given point. Its morphisms preserve the chosen points.

The elementary étale neighbourhoods form the full subcategory where the structural
map induces an isomorphism on residue fields at the chosen point.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- An étale neighbourhood of a point `s : S` is an étale `S`-scheme together with a
selected point lying over `s`. -/
abbrev EtaleNeighborhood (S : Scheme.{u}) (s : S) :=
  (Etale.forget S ⋙ FunctorToTypes.fromOverFunctor Scheme.forget s).Elements

namespace EtaleNeighborhood

/-- The étale `S`-scheme underlying an étale neighbourhood. -/
abbrev toEtale {S : Scheme.{u}} {s : S} (U : EtaleNeighborhood S s) : S.Etale := U.1

/-- The selected point of an étale neighbourhood. -/
abbrev point {S : Scheme.{u}} {s : S} (U : EtaleNeighborhood S s) : U.toEtale.left := U.2.1

/-- The selected point of an étale neighbourhood maps to the specified base point. -/
theorem map_point {S : Scheme.{u}} {s : S} (U : EtaleNeighborhood S s) :
    U.toEtale.hom U.point = s :=
  (FunctorToTypes.mem_fromOverSubfunctor_iff Scheme.forget s U.point).1 U.2.2

/-- Construct an étale neighbourhood from an étale `S`-scheme and a point over `s`. -/
def of {S : Scheme.{u}} {s : S} (U : S.Etale) (u : U.left)
    (hu : U.hom u = s) : EtaleNeighborhood S s :=
  Functor.elementsMk _ U
    ⟨u, (FunctorToTypes.mem_fromOverSubfunctor_iff Scheme.forget s u).2 hu⟩

/-- A morphism of étale neighbourhoods is a morphism in the category of elements of the
point-fibre functor. -/
abbrev Hom {S : Scheme.{u}} {s : S} (V U : EtaleNeighborhood S s) := V ⟶ U

namespace Hom

/-- The morphism of étale `S`-schemes underlying a morphism of étale neighbourhoods. -/
abbrev toEtaleHom {S : Scheme.{u}} {s : S} {V U : EtaleNeighborhood S s}
    (f : Hom V U) : V.toEtale ⟶ U.toEtale := f.val

/-- The underlying scheme morphism preserves the selected points. -/
theorem map_point {S : Scheme.{u}} {s : S} {V U : EtaleNeighborhood S s} (f : Hom V U) :
    f.toEtaleHom.left V.point = U.point := congrArg Subtype.val f.property

/-- Construct a morphism of étale neighbourhoods from a pointed morphism of étale
`S`-schemes. -/
def of {S : Scheme.{u}} {s : S} {V U : EtaleNeighborhood S s}
    (f : V.toEtale ⟶ U.toEtale) (hf : f.left V.point = U.point) : Hom V U :=
  Functor.Elements.homOfMap V U f (Subtype.ext hf)

end Hom

/-- An étale neighbourhood is elementary when its structural morphism induces an
isomorphism on residue fields at the selected point. -/
def IsElementary {S : Scheme.{u}} {s : S} (U : EtaleNeighborhood S s) : Prop :=
  IsIso (U.toEtale.hom.residueFieldMap U.point)

/-- The full subcategory of elementary étale neighbourhoods of the pointed scheme `(S, s)`. -/
abbrev Elementary (S : Scheme.{u}) (s : S) :=
  ObjectProperty.FullSubcategory (fun U : EtaleNeighborhood S s ↦ U.IsElementary)

namespace Elementary

/-- Regard an elementary étale neighbourhood as an object of the elementary full
subcategory. -/
def of {S : Scheme.{u}} {s : S} (U : EtaleNeighborhood S s) (hU : U.IsElementary) :
    Elementary S s where
  obj := U
  property := hU

end Elementary

end EtaleNeighborhood

end AlgebraicGeometry.Scheme

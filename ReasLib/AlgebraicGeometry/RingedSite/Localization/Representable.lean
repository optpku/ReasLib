/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.AmbientSquare
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Localization
public import ReasLib.CategoryTheory.Sites.Localization.Representable.BaseChange
public import ReasLib.CategoryTheory.Sites.Localization.Representable.LowerShriek
public import ReasLib.CategoryTheory.Functor.LeftKanExtension.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Representable comparison for localized morphisms of ringed topoi

This leaf relates the localization of a site-presented morphism at an arrow
`c : U ⟶ f.base.obj V` to localization of its inverse-image adjunction at the corresponding
map of sheafified representables.  The canonical parameter and the slice-topos ambient square
are concrete data.  Compatibility with the forgotten structure maps is exposed separately.

The representable-localization comparison is built from a canonical pullback isomorphism, so
none of the interfaces below ask callers to supply auxiliary `IsIso` witnesses. Generic
base-change conclusions remain `IsIsomorphic` until their natural isomorphisms are constructed.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology
open CategoryTheory.GrothendieckTopology.RepresentableLocalization

noncomputable section

universe u v

namespace RingedSite.Localization.Representable

section StructureObject

end StructureObject

section StructureCompatibility

end StructureCompatibility

section Functoriality

section StructureCompatibility

end StructureCompatibility

end Functoriality

section SiteComparison

section LocalizedMorphism

end LocalizedMorphism

end SiteComparison

section SiteFunctoriality

end SiteFunctoriality

end RingedSite.Localization.Representable

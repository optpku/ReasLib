/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Basic

/-!
# Small affine Zariski site carrier

This leaf owns the full category of affine opens of a scheme with arbitrary
inclusions, together with its comparison topology induced from the category of
all opens.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u})

/-- The object property on `S.Opens` selecting affine open subschemes. -/
abbrev affineOpenObjects : ObjectProperty S.Opens :=
  fun U ↦ IsAffineOpen U

/-- The small affine Zariski site of `S` is the full subcategory of affine open
subschemes of `S`, with all inclusions between them. -/
@[stacks 020T]
abbrev smallAffineZariskiSite : Type u :=
  ObjectProperty.FullSubcategory (affineOpenObjects S)

/-- The inclusion of affine opens into the category of all opens of `S`. -/
abbrev smallAffineZariskiToOpens : S.smallAffineZariskiSite ⥤ S.Opens :=
  ObjectProperty.ι (affineOpenObjects S)

/-- The inclusion of the small affine Zariski site into the small Zariski
site of `S`. -/
abbrev smallAffineZariskiInclusion : S.smallAffineZariskiSite ⥤ S.smallZariskiSite :=
  smallAffineZariskiToOpens S ⋙ smallZariskiOpenFunctor S

/-- The source-scheme functor from the small affine Zariski site. -/
abbrev smallAffineZariskiToScheme : S.smallAffineZariskiSite ⥤ Scheme :=
  smallAffineZariskiInclusion S ⋙ smallZariskiToScheme S

/-- The ambient topology of opens restricted to affine opens of `S`. This is
a comparison topology, distinct from the standard-cover topology in
`ZariskiSite.Affine.Cover`. -/
abbrev smallAffineZariskiRestrictedPrecoverage : Precoverage S.smallAffineZariskiSite :=
  (Opens.grothendieckTopology S).toPrecoverage.comap (smallAffineZariskiToOpens S)

/-- The Grothendieck topology on affine opens obtained by restricting the
ambient topology on `S.Opens`. -/
abbrev smallAffineZariskiRestrictedTopology : GrothendieckTopology S.smallAffineZariskiSite :=
  (smallAffineZariskiRestrictedPrecoverage S).toGrothendieck

end AlgebraicGeometry.Scheme

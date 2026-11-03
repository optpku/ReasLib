/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.LocallyGiven.Simplicial
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct.Basis
public import ReasLib.CategoryTheory.Sites.MorphismOfSites

/-!
# Gluing uniformly bounded below locally given derived modules

Local derived modules indexed by a full subcategory covering an auxiliary site
glue uniquely when negative self-Exts vanish and cohomology has a uniform lower
bound. Compatibility of global isomorphisms is expressed by their restrictions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open RingedSite RingedSite.Hom
open RingedSite.ModuleDerived

noncomputable section

universe u v w uB vB

namespace RingedSite.ModuleDerived

variable {B : Type uB} [Category.{vB} B]
variable [UnivLE.{max u v, w}]

namespace Solution

end Solution

namespace LocallyGiven

end LocallyGiven

end RingedSite.ModuleDerived

universe ιfam u' v'

open scoped SemiRepresentableFamily

namespace RingedSite.ModuleDerived.LocallyGiven

variable {B : Type uB} [Category.{vB} B]
variable [h_univLE : UnivLE.{max u v, w}]

variable {C' : Type u'} [Category.{v'} C']
variable [h_eqC : HasEqualizers C'] [h_pbC : HasPullbacks C']
variable (J' : GrothendieckTopology C') 

variable (ι : B ⥤ C') [h_full : ι.Full] [h_faithful : ι.Faithful]

end RingedSite.ModuleDerived.LocallyGiven

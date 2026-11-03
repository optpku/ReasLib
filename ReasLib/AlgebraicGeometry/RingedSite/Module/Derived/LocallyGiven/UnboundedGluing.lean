/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.LocallyGiven.Gluing
public import ReasLib.AlgebraicGeometry.RingedSite.FiberwiseSerre

/-!
# Unbounded gluing of locally given derived modules

Local derived modules with cohomology in a fiberwise weak Serre family glue
uniquely when negative self-Exts vanish and their indexing category covers an
auxiliary site whose functor preserves equalizers and pullbacks.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open RingedSite RingedSite.Hom RingedSite.Localization
open RingedSite.ModuleDerived
open scoped SemiRepresentableFamily

noncomputable section

universe ιfam wι u v w uB vB u' v'

namespace RingedSite.ModuleDerived.LocallyGiven

variable {B : Type uB} [Category.{vB} B]
variable [UnivLE.{max u v, w}]

end RingedSite.ModuleDerived.LocallyGiven

namespace RingedSite.ModuleDerived.LocallyGiven

variable {B : Type uB} [Category.{vB} B]
variable [h_univLE : UnivLE.{max u v, w}]

variable {C' : Type u'} [Category.{v'} C']
variable [h_eqC : HasEqualizers C'] [h_pbC : HasPullbacks C']
variable (J' : GrothendieckTopology C') 

variable (ι : B ⥤ C') [h_full : ι.Full] [h_faithful : ι.Faithful]

end RingedSite.ModuleDerived.LocallyGiven

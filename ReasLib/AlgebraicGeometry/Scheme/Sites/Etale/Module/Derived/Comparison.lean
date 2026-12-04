/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.RingedTopos
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Zariski
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Restriction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Underlying
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Pullback
public import ReasLib.CategoryTheory.Sites.Derived.Sections

/-!
# Derived sections and pullback for étale modules

This module re-exports the derived categories of sheaves of modules on
ringed sites, the small-to-big étale comparison of ringed topoi, and the
restriction interfaces for scheme sites. It also brings together derived
module pullback, derived sections of abelian sheaves, and the interfaces
for viewing derived sections of modules as derived additive sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale.Small
open AlgebraicGeometry.Scheme.Etale.SmallToBig
open AlgebraicGeometry.StandardTopology.Big
open RingedSite.Hom.ModuleSections.Underlying

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Etale.Module.Derived

variable {S T : Scheme.{u}}

end AlgebraicGeometry.Scheme.Etale.Module.Derived

end

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.FppfEtale.Modules
public import ReasLib.AlgebraicGeometry.GroupoidsOver.HigherDirectImage
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Absolute
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Grothendieck
public import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Fppf and étale cohomology for categories fibred in groupoids

This module re-exports the fppf and étale module-sheaf infrastructure for categories fibred in
groupoids over a scheme. It brings together higher direct images on the associated sites and
derived sections of module sheaves on ringed sites. It also exposes the sheaf functors for
comparing two topologies on one category and the enough-injectives results for abelian sheaves.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.FppfEtale

variable {S : Scheme.{u}} {X : GroupoidsOver S} 

end AlgebraicGeometry.GroupoidsOver.FppfEtale

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Subobject
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Ideals of sections of ideal sheaves

This leaf owns the sectionwise ideal associated to a subobject of the unit
module sheaf on a ringed site.  It is independent of any particular ringed
space, closed immersion, or scheme.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.IdealSheaf

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

variable {𝒪 : Sheaf J CommRingCat.{w}}

/-- The ideal of sections over `U` cut out by an ideal sheaf; its carrier is the
section image of the underlying module-sheaf subobject. -/
@[stacks 0GLY "sectionwise ideal"]
noncomputable def sections
    (I : Subobject (unitModule J 𝒪))
    (U : Cᵒᵖ) : Ideal (𝒪.obj.obj U) :=
  SheafOfModules.Subobject.sections I U

end SheafOfModules.RingedSite.IdealSheaf

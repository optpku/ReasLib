/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject.Derived.Regular
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.DerivedHom
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Regular
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Functor

/-!
# Self-Ext comparison for derived tensoring

This file compares the canonical cohomological self-Ext map for `K` with the map obtained by
applying derived tensor to the shifted self-Homs of the regular `endDGA K`-module.  The comparison
is expressed against the generic owners for enriched Hom cohomology and regular DG-module
self-extensions.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open CategoryTheory.CochainComplex.Enriched
open DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace SheafOfModules.RingedSite.TensorWithObject.Derived

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable {O : Sheaf J CommRingCat.{max u v}}

end SheafOfModules.RingedSite.TensorWithObject.Derived

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import ReasLib.CategoryTheory.InverseSystem.Sequential.PrincipalTorsion
public import ReasLib.Algebra.Category.ModuleCat.Topology.Limit
public import ReasLib.RingTheory.Ideal.Principal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Global sections of principal torsion systems

Applying global sections to a principal torsion inverse system produces the canonical module
tower used in finiteness, regularity, and projection-kernel statements.  The tower view is kept
in this ReasLib leaf so topological-space and other site presentations share the same API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped PrincipalIdeal

noncomputable section

universe u v w

namespace CategoryTheory.SequentialInverseSystem.PrincipalTorsion.GlobalSections

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable {A : Type w} [CommRing A]
variable [HasWeakSheafify J (ModuleCat A)]
variable [HasGlobalSectionsFunctor J (ModuleCat A)]

/-- The module-valued global-sections tower associated with a sequential system of module sheaves. -/
@[stacks 0BLB "global-sections tower of a principal torsion system"]
abbrev tower
    (F : SequentialInverseSystem (Sheaf J (ModuleCat A))) :
    SequentialInverseSystem (ModuleCat A) :=
  F ⋙ Sheaf.Γ J (ModuleCat A)

end CategoryTheory.SequentialInverseSystem.PrincipalTorsion.GlobalSections

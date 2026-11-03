/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Underlying
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Underlying additive derived sections

Derived sections of module sheaves can be compared with the derived sections of their
underlying additive sheaves. These comparisons factor through the forgetful functors
on the categories of section modules.
-/

open CategoryTheory CategoryTheory.Limits
open ComplexShape Opposite

noncomputable section

universe z u v w

namespace RingedSite.Hom.ModuleSections

namespace Underlying

end Underlying

namespace Underlying

end Underlying

end RingedSite.Hom.ModuleSections

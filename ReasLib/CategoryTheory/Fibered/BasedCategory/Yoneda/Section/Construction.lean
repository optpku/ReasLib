/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Yoneda.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.SliceSection.Comparison
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Identity
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Cartesian
import Mathlib.Tactic.CrossRefAttribute

/-!
# Explicit-cleavage based Yoneda section

This file owns the section functor selected by a cleavage and the objectwise unit and counit
comparisons. Naturality and equivalence packaging live in downstream focused leaves.
-/

@[expose] public section

universe uC vC uS vS

namespace CategoryTheory

open Functor

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]
variable {p : S ⥤ C}

namespace BasedCategory.Yoneda

namespace sectionOfCleavage

end sectionOfCleavage

end BasedCategory.Yoneda

end CategoryTheory

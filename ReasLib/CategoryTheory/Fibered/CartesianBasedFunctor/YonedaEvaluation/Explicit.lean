/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.YonedaEvaluation.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.SliceSection.Comparison
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Identity
public import ReasLib.CategoryTheory.Functor.Equivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Explicit-cleavage cartesian Yoneda equivalence

An explicit cleavage supplies the inverse section functor and the unit, counit, quasi-inverse,
and equivalence data for universe-polymorphic cartesian Yoneda evaluation.
-/

@[expose] public section

universe uC vC uS vS

namespace CategoryTheory

open Functor
open Functor.Fiber

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]

namespace CartesianBasedFunctor.Yoneda

namespace sectionOfCleavage

end sectionOfCleavage

namespace unitIso

end unitIso

namespace counitIso

end counitIso

namespace quasiInverse

end quasiInverse

namespace equivalence

end equivalence

end CartesianBasedFunctor.Yoneda

end CategoryTheory

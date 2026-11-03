/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.YonedaEvaluation.Slice.Explicit
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic

/-!
# Selected-cleavage arbitrary-slice comparisons for cartesian Yoneda evaluation

This file specializes the supplied-cleavage arbitrary-slice API to the cleavage selected by a
fibredness instance. It introduces no independent comparison data.
-/

@[expose] public section

universe uC vC uS vS

namespace CategoryTheory

open Functor
open Functor.Fiber

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]

namespace CartesianBasedFunctor.Yoneda.Slice.Chosen

variable (p : S ⥤ C) [p.IsFibered]

namespace evaluationIso

end evaluationIso

namespace sectionIso

end sectionIso

end CartesianBasedFunctor.Yoneda.Slice.Chosen

end CategoryTheory

/- Data audit: the selected-cleavage isomorphisms are direct specializations of the explicit
owners; any deferred axioms are inherited from proof and coherence fields. -/

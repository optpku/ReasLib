/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.YonedaEvaluation.Slice.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Transport

/-!
# Explicit-cleavage arbitrary-slice comparisons for cartesian Yoneda evaluation

This file compares arbitrary-slice evaluation with reindexing for a supplied cleavage. It owns
the fiber isomorphisms and their computation, naturality, and slice-restriction interfaces.
-/

@[expose] public section

universe uC vC uS vS

namespace CategoryTheory

open Functor
open Functor.Fiber

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]

namespace CartesianBasedFunctor.Yoneda.Slice.Explicit

namespace evaluationIsoAmbient

end evaluationIsoAmbient

namespace evaluationIso

end evaluationIso

namespace sectionIso

end sectionIso

end CartesianBasedFunctor.Yoneda.Slice.Explicit

end CategoryTheory

/- Data audit: both fiber isomorphisms reuse the neutral slice-section comparison and the supplied
cleavage section; deferred axioms occur only in their proof and coherence fields. -/

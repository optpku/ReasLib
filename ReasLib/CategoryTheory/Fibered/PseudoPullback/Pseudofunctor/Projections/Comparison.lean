/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Pseudofunctor.Construction.Action
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Projection
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projection comparisons for the explicit pseudo-pullback pseudofunctor

The first- and second-projection comparison isomorphisms and direct readouts of both cells.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open BasedFunctor
open BasedNatIso
open Functor.IsHomLift
open Functor.Fiber
open CategoricalPullback
open scoped CategoricalPullback
open scoped Bicategory BasedFunctor Pseudofunctor.StrongTrans

universe u v w vB

namespace CategoryTheory

open Bicategory

namespace BasedCategory

variable {C : Type u} [Category.{v} C]

namespace PseudoPullback

noncomputable section

end

end PseudoPullback

end BasedCategory

end CategoryTheory

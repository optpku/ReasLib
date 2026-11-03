/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Pseudofunctor.Construction.Action
public import ReasLib.CategoryTheory.Bicategory.Equivalence.Pseudofunctor.Mapping
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalences induced by the explicit pseudo-pullback pseudofunctor

The equivalence of explicit pseudo-pullbacks induced by an equivalence of bundled cospans,
together with direct readouts of its structure maps.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped Bicategory

universe u v w vB

namespace CategoryTheory

namespace BasedCategory

variable {C : Type u} [Category.{v} C]

namespace PseudoPullback

noncomputable section

end

end PseudoPullback

end BasedCategory

end CategoryTheory

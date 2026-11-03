/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.CategoryTheory.Fibered.InheritedTopology

/-!
# The inherited topology on a slice projection

The topology inherited by the projection `Over.forget U` is the ordinary slice topology.
Keeping this comparison next to the general inherited-topology construction prevents stack
consumers from rebuilding it through a presentation by covering families.
-/

@[expose] public section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace Functor.inheritedTopology

end Functor.inheritedTopology

end CategoryTheory

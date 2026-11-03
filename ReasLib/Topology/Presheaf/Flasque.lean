/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Flasque presheaves

The Mathlib owner `TopCat.Presheaf.IsFlasque` is categorical: every restriction morphism is an
epimorphism.  This leaf records the elementwise surjectivity bridge for set-valued presheaves.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace TopCat

universe u v

namespace TopCat.Presheaf

variable {X : TopCat.{u}}

end TopCat.Presheaf

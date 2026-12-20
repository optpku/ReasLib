/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Sites.Grothendieck

/-!
# Sheaf-theoretically empty objects: basic site API

The intrinsic content of sheaf-theoretic emptiness is that the bottom sieve is
covering.  Sheafification and representable characterizations live in the
parent bridge module.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C]

/-- An object is sheaf-theoretically empty exactly when its bottom sieve is a
cover. -/
@[stacks 04B5]
def IsSheafTheoreticallyEmpty (J : GrothendieckTopology C) (U : C) : Prop :=
  (⊥ : Sieve U) ∈ J U

namespace IsSheafTheoreticallyEmpty

end IsSheafTheoreticallyEmpty

end CategoryTheory.GrothendieckTopology

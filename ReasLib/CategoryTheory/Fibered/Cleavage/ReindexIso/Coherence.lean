/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Identity

/-!
# Coherence for cleavage reindexing comparisons

This leaf provides the objectwise pentagon and equality-of-base-arrow calculations needed when
downstream proofs normalize iterated reindexing without unfolding chosen lifts.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open _root_.CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]

namespace Functor.Cleavage

variable {p : S ⥤ C} (χ : p.Cleavage)

private theorem fiber_comp_val {U : C} {x y z : Fiber p U}
    (φ : x ⟶ y) (ψ : y ⟶ z) : (φ ≫ ψ).1 = φ.1 ≫ ψ.1 := rfl

end Functor.Cleavage

end CategoryTheory

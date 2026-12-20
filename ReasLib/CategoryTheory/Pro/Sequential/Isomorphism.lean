/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Pro.Sequential.Shift
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Isomorphisms of sequential pro-morphism representatives

The categorical notion of invertibility belongs to `IsIso r.toHom`.  A sequential presentation
also has a useful concrete inverse criterion, stated here in terms of another monotone
representative and common refinements.
-/

@[expose] public section

open CategoryTheory Opposite

universe u v uD vD

namespace CategoryTheory

namespace Pro.SequentialHom

variable {C : Type u} [Category.{v} C]
variable {X Y : SequentialInverseSystem C}

/-- A natural transformation `α : X ⟶ Y` and a map `Y.shift c ⟶ X` are inverse up to the
transition maps across the fixed shift `c`.

This is the constant-shift criterion commonly used to identify two sequential presentations of
the same pro-object. -/
@[stacks 0G3K "constant-shift inverse for sequential pro-objects"]
def IsShiftInverse (α : X ⟶ Y) (c : ℕ) (β : Y.shift c ⟶ X) : Prop :=
  (∀ n : ℕ,
      α.app (op (c + n)) ≫ β.app (op n) =
        X.transitionMap (Nat.le_add_left n c)) ∧
    ∀ n : ℕ,
      β.app (op n) ≫ α.app (op n) =
        Y.transitionMap (Nat.le_add_left n c)

namespace IsShiftInverse

end IsShiftInverse

namespace IsShiftedInverse

end IsShiftedInverse

namespace HasRepresentativeInverse

end HasRepresentativeInverse

end Pro.SequentialHom

end CategoryTheory

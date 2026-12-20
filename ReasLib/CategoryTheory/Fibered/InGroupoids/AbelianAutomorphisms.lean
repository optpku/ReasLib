/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Grp.Basic
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Fibers
import Mathlib.Tactic.CrossRefAttribute

/-!
# Abelian automorphism groups in fibers

The condition in this module belongs to a projection fibred in groupoids, not
to a particular site or a bundled stack.  It supplies the canonical
multiplicative commutative group of automorphisms in every fiber.
-/

@[expose] public section

universe uC vC uS vS

namespace CategoryTheory

namespace Functor.IsFibered.InGroupoids

variable {C : Type uC} {S : Type uS}
variable [Category.{vC} C] [Category.{vS} S]

/-- The abelianity hypothesis in Lemma 8.11.8 (tag 0CJY): a category fibred in groupoids has
abelian automorphism groups when the endomorphisms of every object in every standard fiber
commute. -/
@[stacks 0CJY "abelian automorphism groups in fibres"]
class Automorphism.IsAbelian
    (p : S ⥤ C) [Functor.IsFibered.InGroupoids p] : Prop where
  /-- Endomorphisms of one fiber object commute under categorical composition. -/
  comm {U : C} (x : p.Fiber U) (f g : x ⟶ x) : f ≫ g = g ≫ f

variable (p : S ⥤ C) [Functor.IsFibered.InGroupoids p]
variable [Automorphism.IsAbelian p]

end Functor.IsFibered.InGroupoids

end CategoryTheory

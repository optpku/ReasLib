/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Directed colimits in `CommAlgCat`

This leaf presents the explicit ring direct limit of a preorder-indexed diagram of
commutative algebras as a cocone in `CommAlgCat`.  The algebra structure is a
named construction rather than a global instance: the diagram determines it,
but a bare direct-limit carrier does not retain that diagram as typeclass data.
The stage and index universes are independent; only the cocone-level owner
raises the stage universe to the index level so its apex remains in the same
`CommAlgCat`.
-/

@[expose] public section

open CategoryTheory Limits

universe u v w z

noncomputable section

namespace CommAlgCat.DirectLimit

variable {R : Type u} [CommRing R]
variable {I : Type v} [Preorder I]

/-- The underlying ring of the direct limit of a preorder-indexed diagram of
commutative `R`-algebras. -/
@[stacks 00QV "commutative-algebra direct limit"]
abbrev ring (F : I ⥤ CommAlgCat.{w} R) : Type max w v :=
  Ring.DirectLimit (fun i ↦ ↑(F.obj i))
    (fun _ _ h ↦ (F.map (homOfLE h)).hom)

end CommAlgCat.DirectLimit

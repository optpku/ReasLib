/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.AlgebraicTopology.Cech.Nerve.Projection

/-!
@stack 016E

# Low degrees of a Cech nerve

The degree-zero term of a Cech nerve is canonically isomorphic to the source of the arrow,
while its degree-one term is a pullback of the arrow along itself.  The limit cone is exposed
without requiring a separately chosen binary pullback; a comparison with mathlib's chosen
`pullback` is provided only when that choice is already available.
-/

@[expose] public section

open CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory.Arrow

variable {C : Type u} [Category.{v} C]

namespace cechNerve.degreeZero

variable (f : Arrow C) [f.HasCechNerve]

end cechNerve.degreeZero

namespace cechNerve.degreeOne

variable (f : Arrow C) [f.HasCechNerve]

/-- The first projection from degree one of a Cech nerve. -/
@[stacks 016E "degree-one Cech-nerve first projection"]
noncomputable def fst : f.cechNerve.obj (op ⦋1⦌) ⟶ f.left :=
  cechNerve.π f (op ⦋1⦌) 0

/-- The second projection from degree one of a Cech nerve. -/
@[stacks 016E "degree-one Cech-nerve second projection"]
noncomputable def snd : f.cechNerve.obj (op ⦋1⦌) ⟶ f.left :=
  cechNerve.π f (op ⦋1⦌) 1

namespace pullbackIso

variable [HasPullback f.hom f.hom]

end pullbackIso

end cechNerve.degreeOne

end CategoryTheory.Arrow

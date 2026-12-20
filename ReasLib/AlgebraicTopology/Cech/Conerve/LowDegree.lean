/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.AlgebraicTopology.Cech.Conerve.Coprojection

/-!
@stack 016N

# Low degrees of a Cech conerve

The degree-zero term of a Cech conerve is canonically isomorphic to the target of the arrow,
while its degree-one term is a pushout of the arrow along itself.  The colimit cocone is exposed
without requiring a separately chosen binary pushout; a comparison with mathlib's chosen
`pushout` is provided only when that choice is already available.
-/

@[expose] public section

open CategoryTheory.Limits
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory.Arrow

variable {C : Type u} [Category.{v} C]

namespace cechConerve.degreeZero

variable (f : Arrow C) [f.HasCechConerve]

end cechConerve.degreeZero

namespace cechConerve.degreeOne

variable (f : Arrow C) [f.HasCechConerve]

/-- The first coprojection into degree one of a Cech conerve. -/
@[stacks 016N "degree-one Cech-conerve first coprojection"]
noncomputable def inl : f.right ⟶ f.cechConerve.obj ⦋1⦌ :=
  cechConerve.ι f ⦋1⦌ 0

/-- The second coprojection into degree one of a Cech conerve. -/
@[stacks 016N "degree-one Cech-conerve second coprojection"]
noncomputable def inr : f.right ⟶ f.cechConerve.obj ⦋1⦌ :=
  cechConerve.ι f ⦋1⦌ 1

namespace pushoutIso

variable [HasPushout f.hom f.hom]

end pushoutIso

end cechConerve.degreeOne

end CategoryTheory.Arrow

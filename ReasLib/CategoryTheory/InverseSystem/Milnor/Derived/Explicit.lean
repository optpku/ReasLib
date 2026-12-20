/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Milnor.ProductCone
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# First Derived Limits on Explicit Product Cones

This file gives the Milnor cokernel construction independently of derived categories, retaining
an explicitly supplied product `LimitCone`. Consequently constructions with chosen products do
not acquire a global countable-product assumption merely to form their first derived limit.
-/

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v

namespace CategoryTheory.SequentialInverseSystem.Milnor.ProductCone

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The first derived inverse limit presented as the cokernel of the Milnor
difference on an explicitly supplied product cone. -/
@[stacks 08TC]
abbrev R1 (K : SequentialInverseSystem C)
    (P : LimitCone (Discrete.functor K.family))
    [HasCokernel (difference K P)] : C :=
  cokernel (difference K P)

namespace R1

/-- The quotient from an explicitly supplied product cone to its Milnor cokernel. -/
abbrev π (K : SequentialInverseSystem C)
    (P : LimitCone (Discrete.functor K.family))
    [HasCokernel (difference K P)] : P.cone.pt ⟶ R1 K P :=
  cokernel.π (difference K P)

end R1

end CategoryTheory.SequentialInverseSystem.Milnor.ProductCone

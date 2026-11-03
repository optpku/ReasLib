/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CohenMacaulay
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/- Definition 37.22.1 (1): Cohen--Macaulayness of a scheme morphism at a point. -/
@[stacks 045R] #check (AlgebraicGeometry.Scheme.Hom.CohenMacaulayAt :
  {X Y : Scheme.{u}} → (X ⟶ Y) → X → Prop)

/- Definition 37.22.1 (2): a Cohen--Macaulay scheme morphism is Cohen--Macaulay at every
point of its source. -/
@[stacks 045R] #check (AlgebraicGeometry.CohenMacaulay :
  {X Y : Scheme.{u}} → (X ⟶ Y) → Prop)

end AlgebraicGeometry

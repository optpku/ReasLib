/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Radicial
import StacksCheckRecall

@[expose] public section

open CategoryTheory.MorphismProperty

universe u

/- Definition 29.10.1: A scheme morphism is universally injective when every
base change is injective on underlying topological spaces. It is radicial when
it is injective on points and every induced residue-field map is purely
inseparable. -/

#check (AlgebraicGeometry.universallyInjective_iff :
  ∀ {X S : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ S),
    AlgebraicGeometry.UniversallyInjective f ↔
      universally (AlgebraicGeometry.topologically (Function.Injective ·)) f)


/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Descent.MorphismProperty

/-!
# Effective descent for properties of scheme morphisms

This compatibility module reexports the reusable definitions of effectivity
and descent for properties of scheme morphisms.
-/

open CategoryTheory

universe u v

#check (AlgebraicGeometry.DescentTopology : Type)

#check (@AlgebraicGeometry.DescentTopology.precoverage :
  AlgebraicGeometry.DescentTopology → Precoverage AlgebraicGeometry.Scheme.{u})

#check (AlgebraicGeometry.DescentTopology.ofStandard :
  AlgebraicGeometry.StandardTopology → AlgebraicGeometry.DescentTopology)


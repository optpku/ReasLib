/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Descent.Canonical
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u v

/- Definition 59.16.1 (1): descent data for quasi-coherent sheaves along a
family of scheme morphisms with fixed target. -/
@[stacks 03O7] #check
  (@AlgebraicGeometry.Scheme.QCoh.DescentData :
    {I : Type v} → {S : Scheme.{u}} →
      (X : I → Scheme.{u}) → ((i : I) → X i ⟶ S) →
        Type (max (u + 1) v))

/- Definition 59.16.1 (2): effectivity of a quasi-coherent descent datum. -/

/- Companion bridge: effectivity is equivalent to being isomorphic to the
canonical descent datum of a quasi-coherent sheaf on the target. -/


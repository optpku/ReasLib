/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Graph
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Graph

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

/- The graph morphism compatibility surface. -/
#check (AlgebraicGeometry.SchemeOverField.graph :
  ∀ {k : Type u} [Field k]
    {X Y : AlgebraicGeometry.SchemeOverField k} (f : Y ⟶ X),
    Y.left ⟶ pullback X.hom Y.hom)

/- The first-projection computation for graph morphisms. -/

/- The second-projection computation for graph morphisms. -/

/- The closed-immersion instance for graph morphisms. -/

/- The integral graph-cycle construction. -/

/- The pushforward formula for the integral graph cycle. -/


/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.CompletedQuadricCone
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry

universe u

/- Example 52.27.7: the Picard group of the punctured spectrum of the completed quadric cone is nontrivial. -/

/- Example 52.27.7 (1): the ambient ring is the four-variable formal power-series ring. -/
@[stacks 0F2J]
#check
  (AlgebraicGeometry.CompletedQuadricCone.AmbientRing :
    ∀ (k : Type u) [Field k], Type u)

/- Example 52.27.7 (2): the four formal coordinates are available in the ambient ring. -/
@[stacks 0F2J]
#check
  (AlgebraicGeometry.CompletedQuadricCone.x :
    ∀ (k : Type u) [Field k],
      AlgebraicGeometry.CompletedQuadricCone.AmbientRing k)
#check
  (AlgebraicGeometry.CompletedQuadricCone.y :
    ∀ (k : Type u) [Field k],
      AlgebraicGeometry.CompletedQuadricCone.AmbientRing k)
#check
  (AlgebraicGeometry.CompletedQuadricCone.z :
    ∀ (k : Type u) [Field k],
      AlgebraicGeometry.CompletedQuadricCone.AmbientRing k)
#check
  (AlgebraicGeometry.CompletedQuadricCone.w :
    ∀ (k : Type u) [Field k],
      AlgebraicGeometry.CompletedQuadricCone.AmbientRing k)

/- Example 52.27.7 (3): the defining relation and quotient ring are explicit. -/
@[stacks 0F2J]
#check
  (AlgebraicGeometry.CompletedQuadricCone.relation :
    ∀ (k : Type u) [Field k],
      AlgebraicGeometry.CompletedQuadricCone.AmbientRing k)
#check
  (AlgebraicGeometry.CompletedQuadricCone.relationIdeal :
    ∀ (k : Type u) [Field k],
      Ideal (AlgebraicGeometry.CompletedQuadricCone.AmbientRing k))
#check
  (AlgebraicGeometry.CompletedQuadricCone.Ring :
    ∀ (k : Type u) [Field k], Type u)

/- Example 52.27.7 (4): the quotient coordinates and coordinate ideal are explicit. -/
@[stacks 0F2J]
#check
  (AlgebraicGeometry.CompletedQuadricCone.xBar :
    ∀ (k : Type u) [Field k], AlgebraicGeometry.CompletedQuadricCone.Ring k)
#check
  (AlgebraicGeometry.CompletedQuadricCone.yBar :
    ∀ (k : Type u) [Field k], AlgebraicGeometry.CompletedQuadricCone.Ring k)
#check
  (AlgebraicGeometry.CompletedQuadricCone.zBar :
    ∀ (k : Type u) [Field k], AlgebraicGeometry.CompletedQuadricCone.Ring k)
#check
  (AlgebraicGeometry.CompletedQuadricCone.wBar :
    ∀ (k : Type u) [Field k], AlgebraicGeometry.CompletedQuadricCone.Ring k)
#check
  (AlgebraicGeometry.CompletedQuadricCone.ideal :
    ∀ (k : Type u) [Field k],
      Ideal (AlgebraicGeometry.CompletedQuadricCone.Ring k))

/- Example 52.27.7 (5): the completed quadric cone is local and has a punctured spectrum. -/

/- Example 52.27.7 (6): the quotient coordinates satisfy the defining equation. -/

/- Example 52.27.7 (7): the completed quadric cone has Krull dimension three. -/

/- Example 52.27.7 (8): the coordinate ideal defines an effective Cartier divisor. -/

/- Example 52.27.7 (9): the positive divisor sheaf has nonzero Picard class. -/

/- Example 52.27.7 (10): the quotient by the coordinate ideal has depth two. -/

/- Example 52.27.7 (11): the coordinate ideal has depth three. -/

/- Example 52.27.7 (12): the coordinate ideal is the global sections of the negative divisor sheaf. -/

/- Example 52.27.7 (13): the coordinate ideal is not principal. -/

/- Example 52.27.7 (14): the negative divisor sheaf is not trivial. -/

/- Example 52.27.7 (15): the coordinate ideal extends to each coordinate localization. -/
@[stacks 0F2J]
#check
  (AlgebraicGeometry.CompletedQuadricCone.localizedIdeal :
    ∀ (k : Type u) [Field k] (coordinate : AlgebraicGeometry.CompletedQuadricCone.Ring k),
      Ideal (Localization.Away coordinate))

/- Example 52.27.7 (16): the coordinate ideal is invertible on the first localization chart. -/

/- Example 52.27.7 (17): the coordinate ideal is invertible on the second localization chart. -/

/- Example 52.27.7 (18): the coordinate ideal is invertible on the third localization chart. -/

/- Example 52.27.7 (19): the coordinate ideal is invertible on the fourth localization chart. -/

/- Example 52.27.7 (20): the canonical map to global sections is bijective. -/


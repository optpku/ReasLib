/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Intersection
public import ReasLib.AlgebraicGeometry.ChowGroup.Pushforward
public import ReasLib.AlgebraicGeometry.CycleGroup.Intersection
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.FunctionField
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Variety
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Proper
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Regular
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.IntersectionMultiplicity.Principal
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Product.Proper

/-!
# Cycles from fibers over the projective line

This file defines the cycle of a fiber over a closed point of the projective line, its
intersection with a cycle on the product, and the resulting pushforward to the other factor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveLineFiber

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The projective-line fiber `X × {a}` as a closed subscheme of `X × ℙ¹`. -/
noncomputable def ideal (X : SchemeOverField k) (a : ProjectiveLine.scheme k) :
    (X ⨯ Over.mk (ProjectiveLine.toSpec k)).left.IdealSheafData :=
  (Scheme.PointClosure.reducedStructure a).ideal.comap
    ((prod.snd : X ⨯ Over.mk (ProjectiveLine.toSpec k) ⟶
      Over.mk (ProjectiveLine.toSpec k)).left)

/-- The restriction of a closed subscheme of `X × ℙ¹` to the fiber at `a`, followed by
the first projection to `X`. -/
noncomputable def toX (X : SchemeOverField k)
    (W : (X ⨯ Over.mk (ProjectiveLine.toSpec k)).left.IdealSheafData)
    (a : ProjectiveLine.scheme k) : (W ⊔ ideal X a).subscheme ⟶ X.left :=
  (W ⊔ ideal X a).subschemeι ≫
    (prod.fst : X ⨯ Over.mk (ProjectiveLine.toSpec k) ⟶ X).left

/-- The fiber of `W` at `a`, viewed by its scheme-theoretic image as a closed subscheme
of `X`. -/
noncomputable def image (X : SchemeOverField k)
    (W : (X ⨯ Over.mk (ProjectiveLine.toSpec k)).left.IdealSheafData)
    (a : ProjectiveLine.scheme k) : X.left.IdealSheafData :=
  (toX X W a).ker

end AlgebraicGeometry.ProjectiveLineFiber

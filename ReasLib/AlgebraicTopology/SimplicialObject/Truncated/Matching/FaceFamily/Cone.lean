/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.Diagram
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.FaceFamily
public import ReasLib.AlgebraicTopology.SimplexCategory.HomCode

/-!
@stack 0186

# Explicit face families and matching cones

The next matching diagram has two useful presentations.  Its cones are canonical for category
theory, while `FaceFamily` records only the codimension-one coordinates and their pairwise
compatibility.  This file gives the natural equivalence between those presentations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial SimplexCategory.Truncated

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject.Truncated.matching

variable {C : Type u} [Category.{v} C]

namespace index

/-- The truncated simplex underlying an object of the next matching index. -/
@[stacks 0186 "simplex underlying a matching index"]
abbrev simplex {n : ℕ} (A : matching.index n) : SimplexCategory.Truncated n :=
  A.right.unop

/-- The simplex map to `[n + 1]` underlying an object of the next matching index. -/
@[stacks 0186 "map underlying a matching index"]
abbrev arrow {n : ℕ} (A : matching.index n) :
    (SimplexCategory.Truncated.inclusion n).obj (simplex A) ⟶ ⦋n + 1⦌ :=
  A.hom.unop

/-- The first vertex omitted by the map underlying a matching-index object. The definition is
total; `chosenMissing.spec` records that the fallback cannot occur for this index shape. -/
@[stacks 0186 "missing face of a matching index"]
def chosenMissing {n : ℕ} (A : matching.index n) : Fin (n + 2) :=
  (SimplexCategory.Hom.targetGap? (arrow A)).getD 0

/-- The canonical factorization of a matching-index map through its chosen missing face. -/
@[stacks 0186 "matching-index face factorization"]
def factor {n : ℕ} (A : matching.index n) :
    simplex A ⟶ (⦋n⦌ₙ : SimplexCategory.Truncated n) :=
  SimplexCategory.Truncated.Hom.tr
    (SimplexCategory.factor_δ (arrow A) (chosenMissing A))
    (simplex A).property le_rfl

end index

namespace FaceFamily

variable {n : ℕ} {U : SimplicialObject.Truncated C n}

namespace Compatible

end Compatible

/-- The component at a matching index of the cone reconstructed from a compatible face family. -/
@[stacks 0186 "explicit face-family cone component data"]
def toConeApp {T : C} (F : FaceFamily U T) (A : matching.index n) :
    T ⟶ (matching.diagram U).obj A :=
  F.app (index.chosenMissing A) ≫ U.map (index.factor A).op

namespace coneEquiv

end coneEquiv

namespace coneIso

end coneIso

namespace coneRepresentableBy

end coneRepresentableBy

namespace limitCone

end limitCone

end FaceFamily

end CategoryTheory.SimplicialObject.Truncated.matching

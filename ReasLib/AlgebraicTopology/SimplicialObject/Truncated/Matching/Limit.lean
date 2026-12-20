/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.FaceFamily.Cone
public import Mathlib.CategoryTheory.RepresentedBy
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Matching objects

The matching object is the limit of the canonical matching diagram. Keeping this limit as the
public owner gives downstream constructions projections and a representability API without
committing them to a tuple presentation of the matching families.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial SimplexCategory.Truncated

universe u v

namespace CategoryTheory.SimplicialObject.Truncated

variable {C : Type u} [Category.{v} C]

/-- `HasMatchingObjects C n` asserts existence of the next matching object for every
`n`-truncated simplicial object in `C`. This is weaker than requiring every limit of the
matching-index shape. -/
@[stacks 0189 "existence of matching objects"]
class HasMatchingObjects (C : Type u) [Category.{v} C] (n : ℕ) : Prop where
  /-- Every `n`-truncated simplicial object has its canonical matching limit. -/
  hasLimit (U : SimplicialObject.Truncated C n) : HasLimit (matching.diagram U)

attribute [instance] HasMatchingObjects.hasLimit

namespace HasMatchingObjects

/-- Limits of the matching-index shape supply matching objects. -/
@[stacks 0189 "matching objects from limits of the indexing shape"]
instance ofShape {n : ℕ}
    [HasLimitsOfShape (matching.index n) C] : HasMatchingObjects C n :=
  ⟨fun _ ↦ inferInstance⟩

end HasMatchingObjects

namespace matching

namespace diagram

/-- The matching diagram varies functorially with the truncated simplicial object. -/
@[stacks 0189 "matching-diagram functor"]
def functor (n : ℕ) :
    SimplicialObject.Truncated C n ⥤ matching.index n ⥤ C :=
  (Functor.whiskeringLeft (matching.index n)
    ((SimplexCategory.Truncated n)ᵒᵖ) C).obj
      (StructuredArrow.proj (op (SimplexCategory.mk (n + 1)))
        (SimplexCategory.Truncated.inclusion n).op)

end diagram

/-- The next-degree matching object of a truncated simplicial object. -/
@[stacks 0189 "canonical matching object"]
noncomputable abbrev object {n : ℕ} (U : SimplicialObject.Truncated C n)
    [HasLimit (matching.diagram U)] : C :=
  limit (matching.diagram U)

namespace object

/-- The canonical limit cone defining `matching.object U`. -/
@[stacks 0189 "matching-object limit cone"]
noncomputable def isLimit {n : ℕ} (U : SimplicialObject.Truncated C n)
    [HasLimit (matching.diagram U)] :
    IsLimit (limit.cone (matching.diagram U)) :=
  limit.isLimit _

/-- The projection from the matching object to an indexed face. -/
@[stacks 0189 "matching-object projection"]
noncomputable abbrev π {n : ℕ} (U : SimplicialObject.Truncated C n)
    [HasLimit (matching.diagram U)]
    (A : matching.index n) : object U ⟶ (matching.diagram U).obj A :=
  limit.π (matching.diagram U) A

/-- The canonical matching object represents the cone presheaf of its matching diagram. -/
@[stacks 0189 "matching-cone representability"]
noncomputable def coneRepresentableBy {n : ℕ} (U : SimplicialObject.Truncated C n)
    [HasLimit (matching.diagram U)] :
    (matching.diagram U).cones.RepresentableBy (object U) :=
  (isLimit U).representableBy

/-- The projection from the matching object to its `i`-th codimension-one face. -/
@[stacks 0189 "matching-object face projection"]
noncomputable abbrev face {n : ℕ} (U : SimplicialObject.Truncated C n)
    [HasLimit (matching.diagram U)] (i : Fin (n + 2)) :
    object U ⟶ U.obj (Opposite.op (⦋n⦌ₙ : SimplexCategory.Truncated n)) :=
  π U (matching.face i)

namespace representableBy

end representableBy

end object

/-- A truncated simplicial morphism induces the canonical map between matching objects. Only
the two matching limits involved are required. -/
@[stacks 0189 "map of matching objects"]
noncomputable def map {n : ℕ} {U V : SimplicialObject.Truncated C n}
    [HasLimit (matching.diagram U)] [HasLimit (matching.diagram V)]
    (α : U ⟶ V) : object U ⟶ object V :=
  limMap ((diagram.functor (C := C) n).map α)

namespace functor

namespace yonedaIso

end yonedaIso

end functor
end matching

end CategoryTheory.SimplicialObject.Truncated

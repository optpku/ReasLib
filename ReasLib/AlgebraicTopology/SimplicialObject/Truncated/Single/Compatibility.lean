/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Single.Object
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.StructureMaps

/-!
# Top-degree compatibility data for truncated simplicial objects

This leaf owns the face- and degeneracy-vanishing conditions, their bundled top-degree maps, and
the functorial transport API.  It is independent of the functorial concentrated-object layer.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open SimplexCategory
open scoped SimplexCategory.Truncated Simplicial

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.Truncated

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A]

namespace concentrated

/-- The top face-vanishing condition on a morphism into a truncated simplicial object. -/
@[stacks 0190 "concentrated face condition"]
def FaceCondition {k : ℕ} (V : SimplicialObject.Truncated A k) {B : A}
    (f : B ⟶ V.obj (op (top k))) : Prop :=
  match k with
  | 0 => True
  | n + 1 =>
      ∀ i : Fin (n + 2), f ≫ V.δ i = 0

/-- The top degeneracy-vanishing condition on a morphism out of a truncated simplicial object. -/
@[stacks 0190 "concentrated degeneracy condition"]
def DegeneracyCondition {k : ℕ} (V : SimplicialObject.Truncated A k) {B : A}
    (f : V.obj (op (top k)) ⟶ B) : Prop :=
  match k with
  | 0 => True
  | n + 1 =>
      ∀ i : Fin (n + 1), V.σ i ≫ f = 0

/-- A face-compatible map from an object to the top degree of a truncated simplicial object. -/
@[stacks 0190 "face-compatible top-degree map"]
abbrev FaceMap {k : ℕ} (B : A) (V : SimplicialObject.Truncated A k) :=
  { f : B ⟶ V.obj (op (top k)) // FaceCondition V f }

/-- A degeneracy-compatible map from the top degree of a truncated simplicial object to an
object. -/
@[stacks 0190 "degeneracy-compatible top-degree map"]
abbrev DegeneracyMap {k : ℕ} (V : SimplicialObject.Truncated A k) (B : A) :=
  { f : V.obj (op (top k)) ⟶ B // DegeneracyCondition V f }

namespace FaceMap

end FaceMap

namespace DegeneracyMap

end DegeneracyMap

end concentrated

end CategoryTheory.SimplicialObject.Truncated

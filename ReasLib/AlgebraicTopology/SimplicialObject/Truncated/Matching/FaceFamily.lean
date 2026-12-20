/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.StructureMaps
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Explicit face families for truncated simplicial objects

This file gives the coordinate presentation of compatible face families. It is kept independent
of both the presheaf packaging and the structured-arrow matching diagram, so later comparison
layers do not make either presentation the implementation of the other.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial SimplexCategory.Truncated

universe u v

namespace CategoryTheory.SimplicialObject.Truncated.matching

variable {C : Type u} [Category.{v} C]

namespace FaceFamily

/-- Compatibility of the face coordinates of a prospective simplex. In positive degree, for
`i ≤ j`, the `i`-th coordinate followed by the `j`-th face equals the `(j + 1)`-st coordinate
followed by the `i`-th face. In degree zero there are no compatibility equations. -/
@[stacks 0186 "explicit matching face compatibility"]
def Compatible {n : ℕ} (U : SimplicialObject.Truncated C n) {T : C}
    (app : ∀ _ : Fin (n + 2),
      T ⟶ U.obj (op (⦋n⦌ₙ : SimplexCategory.Truncated n))) : Prop :=
  match n with
  | 0 => True
  | m + 1 =>
      ∀ i j : Fin (m + 2), i ≤ j →
        app i.castSucc ≫ U.δ j = app j.succ ≫ U.δ i

end FaceFamily

/-- An explicit matching face family for the next degree of a truncated simplicial object.
Its coordinates are maps to the current top degree, subject precisely to the simplicial face
compatibility relations. -/
@[stacks 0186 "explicit matching face family"]
structure FaceFamily {n : ℕ} (U : SimplicialObject.Truncated C n) (T : C) where
  /-- The face coordinate indexed by `i : Fin (n + 2)`. -/
  app (i : Fin (n + 2)) :
    T ⟶ U.obj (op (⦋n⦌ₙ : SimplexCategory.Truncated n))
  /-- The face coordinates satisfy the matching compatibility equations. -/
  compatible : FaceFamily.Compatible U app

attribute [stacks 0186 "explicit matching face coordinate"] FaceFamily.app
attribute [stacks 0186 "explicit matching face compatibility law"] FaceFamily.compatible

namespace FaceFamily

variable {n : ℕ} {U V W : SimplicialObject.Truncated C n} {S T R : C}

namespace Compatible

end Compatible

/-- A successor-degree face family constructed from coordinates satisfying the explicit pairwise
compatibility equations. -/
@[stacks 0186 "successor explicit matching face family"]
def succ {m : ℕ} (U : SimplicialObject.Truncated C (m + 1)) {T : C}
    (app : ∀ _ : Fin (m + 3),
      T ⟶ U.obj (op (⦋m + 1⦌ₘ₊₁ : SimplexCategory.Truncated (m + 1))))
    (compatible : ∀ i j : Fin (m + 2), i ≤ j →
      app i.castSucc ≫ U.δ j = app j.succ ≫ U.δ i) :
    FaceFamily U T where
  app := app
  compatible := compatible

end FaceFamily
end CategoryTheory.SimplicialObject.Truncated.matching

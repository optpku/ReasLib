/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.LeftLegDiagonal.Construction

/-!
# Computations for left-leg diagonal squares

This file exposes the construction at the levels used by downstream calculations: cospan
components, relative-diagonal projections, the two complete cone presentations, the resulting
uniqueness cells, and the fields of the final readable square.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory.Bicategory.PseudoPullbackCone.LeftLegDiagonal

open Bicategory
open scoped Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z : B} {f : x ⟶ z} {g : y ⟶ z}

noncomputable section

/-!
# Construction computations for left-leg diagonal squares

Component and projection formulas for the explicit construction layer.
-/

/-- The apex of the common cone is the apex of `P`. -/
@[simp]
theorem cone.pt (P : PseudoPullbackCone f g) : (cone P).pt = P.pt := by
  rfl

/-- The first projection of the common cone is `P.fst`. -/
@[simp]
theorem cone.fst (P : PseudoPullbackCone f g) : (cone P).fst = P.fst := by
  rfl

/-- The second projection of the common cone is `P.fst`. -/
@[simp]
theorem cone.snd (P : PseudoPullbackCone f g) : (cone P).snd = P.fst := by
  rfl

/-- The comparison of the common cone is the identity isomorphism. -/
@[simp]
theorem cone.iso (P : PseudoPullbackCone f g) :
    (cone P).iso = Iso.refl (P.fst ≫ f) := by
  rfl

end

end CategoryTheory.Bicategory.PseudoPullbackCone.LeftLegDiagonal


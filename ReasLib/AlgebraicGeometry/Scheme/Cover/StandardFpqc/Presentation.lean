/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import ReasLib.AlgebraicGeometry.Scheme.Cover.AffineFamily

/-!
# Standard fpqc cover presentations

This module owns finite affine flat chart presentations whose images jointly
cover an affine target, together with their underlying affine families.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A finite family of affine flat maps whose images cover an affine target
scheme. -/
@[stacks 022F]
structure StandardFpqcCover (T : Scheme.{u}) where
  /-- The target scheme is affine. -/
  isAffineTarget : IsAffine T
  /-- The number of charts. -/
  n : ℕ
  /-- The affine source schemes. -/
  U : Fin n → Scheme.{u}
  /-- The chart maps to the target. -/
  map : (j : Fin n) → U j ⟶ T
  /-- Each source chart is affine. -/
  isAffine : ∀ j, IsAffine (U j)
  /-- Each chart map is flat. -/
  flat : ∀ j, Flat (map j)
  /-- The images of the charts jointly cover the target. -/
  cover : ∀ t : T, ∃ j, t ∈ Set.range (map j)

namespace StandardFpqcCover

variable {T : Scheme.{u}}

/-- The finite affine family underlying a standard fpqc cover. -/
def toAffineFamily (cover : StandardFpqcCover T) : AffineFamilyOver T where
  n := cover.n
  U := cover.U
  map := cover.map
  isAffine := cover.isAffine

end StandardFpqcCover

end AlgebraicGeometry

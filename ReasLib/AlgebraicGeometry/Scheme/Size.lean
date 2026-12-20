/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.ObjectProperty.Small
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# The cardinality of a scheme

The size of a scheme is the least infinite cardinal bounding the number of its
affine opens and the cardinality of the ring of sections on each affine open.
The object property `Scheme.sizeLE κ` selects the schemes of size at most `κ`.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Cardinal AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

/-- The size of a scheme is the supremum of the countable cardinal, the cardinality
of its affine opens, and the cardinalities of their section rings. -/
noncomputable def size (X : Scheme.{u}) : Cardinal.{u} :=
  ℵ₀ ⊔ #X.affineOpens ⊔ ⨆ U : X.affineOpens, #(Γ(X, U))

/-- The size of a scheme is the maximum of the countable cardinal, the cardinality
of its affine opens, and the supremum of their section-ring cardinalities. -/
theorem size_eq (X : Scheme.{u}) :
    size X = max (max ℵ₀ (#X.affineOpens)) (⨆ U : X.affineOpens, #(Γ(X, U))) := by
  rfl

/-- The object property of schemes of size at most `κ`. -/
def sizeLE (κ : Cardinal.{u}) : ObjectProperty Scheme.{u} :=
  fun X ↦ X.size ≤ κ

/-- Membership in `sizeLE κ` is the inequality `size X ≤ κ`. -/
theorem sizeLE_iff (κ : Cardinal.{u}) (X : Scheme.{u}) :
    sizeLE κ X ↔ X.size ≤ κ := by
  rfl

namespace sizeLE

end sizeLE

end AlgebraicGeometry.Scheme

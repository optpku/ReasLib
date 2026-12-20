/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite

/-!
# Self-products of the projective line as algebraic spaces

Finite self-products of the projective line over a field have canonical coordinate
projections. Morphisms from nonempty self-products to separated finite-type
algebraic spaces factor through such projections followed by finite morphisms.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The `n`-fold self-product of `P¹` over `Spec k`, as an algebraic space. -/
def projectiveLineSelfProduct (k : Type u) [Field k] (n : ℕ) :
    AlgebraicSpace (Spec (CommRingCat.of k)) :=
  ofOver (piObj (fun _ : Fin n ↦ ProjectiveSpace.schemeOver k 1))

/-- `projectiveLineSelfProduct k n` is `ofOver` of the finite product of `n`
copies of `ProjectiveSpace.schemeOver k 1` in `Over (Spec k)`. -/
theorem projectiveLineSelfProduct_eq (k : Type u) [Field k] (n : ℕ) :
    projectiveLineSelfProduct k n =
      ofOver (piObj (fun _ : Fin n ↦ ProjectiveSpace.schemeOver k 1)) :=
  rfl

/-- The morphism `(P¹_k)^n ⟶ (P¹_k)^m` induced by reindexing the factors along
`e : Fin m → Fin n`. -/
def projectiveLineSelfProductπ (k : Type u) [Field k] {n m : ℕ}
    (e : Fin m → Fin n) :
    projectiveLineSelfProduct k n ⟶ projectiveLineSelfProduct k m :=
  SchemeRealization.ofOverMap
    (Pi.lift fun j ↦ Pi.π (fun _ : Fin n ↦ ProjectiveSpace.schemeOver k 1) (e j))

end AlgebraicGeometry.AlgebraicSpace

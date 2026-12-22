/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import ReasLib.NumberTheory.FunctionField.LocalAdele
public import ReasLib.NumberTheory.Automorphic.CuspForm

/-!
# Finite-level adelic cusp forms for general linear groups
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory Matrix
open Finset TopologicalSpace
open scoped RestrictedProduct

universe u v

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]
variable (X : SchemeOverField k)
variable [Curve X] [Smooth X.hom]  [GeometricallyIrreducible X.hom]

/-- The nilpotent part of the unipotent radical of the standard parabolic of
type `c`: strictly block-upper-triangular matrices. -/
def unipotentRadicalNilpotent {R : Type u} [CommRing R] {n : ℕ}
    (c : Composition n) (z : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j ↦ if c.index i < c.index j then z i j else 0

/-- Index of a strict block-upper coordinate of the unipotent radical of the
standard parabolic of type `c`. -/
structure UnipotentCoordIndex {n : ℕ} (c : Composition n) where
  /-- The row index of the coordinate. -/
  row : Fin n
  /-- The column index of the coordinate. -/
  col : Fin n
  /-- The coordinate is strictly block-upper for `c`. -/
  block_lt : c.index row < c.index col

/-- Package a strictly block-upper pair as a unipotent coordinate index. -/
def UnipotentCoordIndex.of {n : ℕ} (c : Composition n) (row col : Fin n)
    (block_lt : c.index row < c.index col) : UnipotentCoordIndex c :=
  ⟨row, col, block_lt⟩

namespace CuspFormGL

variable {X}
variable {n : ℕ} {U : X.left.Opens} {Λ : Type v} [CommRing Λ]

end CuspFormGL

end AlgebraicGeometry.SchemeOverField

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Bounds on relative embedding dimension

A morphism of schemes has embedding dimension at most a natural number `e` if at every
point of its source the relative tangent space has rank at most `e` over the residue field
of that point. The bound uses cardinal rank, so it can be stated without a
finite-dimensionality hypothesis.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A scheme morphism has embedding dimension at most `e` if every relative tangent space
has residue-field rank at most the finite cardinal `e`. -/
def HasEmbeddingDimensionLE {X Y : Scheme.{u}} (f : X ⟶ Y) (e : ℕ) : Prop :=
  ∀ x : X, Module.rank (X.residueField x) (relativeTangentSpaceAt f x) ≤ (e : Cardinal)

end AlgebraicGeometry.Scheme.Hom

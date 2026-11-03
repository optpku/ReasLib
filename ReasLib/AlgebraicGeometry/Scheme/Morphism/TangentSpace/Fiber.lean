/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.Basic

/-!
# Tangent spaces of scheme-theoretic fibers

This file compares the relative tangent space of a scheme morphism at a point
with the tangent space of its scheme-theoretic fiber at the distinguished point.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The tangent space of the scheme-theoretic fiber over `f x` at the point
`f.asFiber x`, modeled by derivations from its fiber stalk to `κ(x)`. -/
abbrev fiberRelativeTangentSpaceAt {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) : Type _ :=
  Derivation (Y.residueField (f x)) (fiberStalkAt f x) (X.residueField x)

end AlgebraicGeometry.Scheme.Hom

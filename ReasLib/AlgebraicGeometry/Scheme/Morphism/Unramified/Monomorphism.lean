/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Basic

/-!
# Unramified morphisms and monomorphisms

This module re-exports the basic theory of unramified morphisms, scheme-theoretic
fibers, and universal injectivity. The scheme-theoretic fiber over a point is
formed by base change to its residue field. Universal injectivity is
characterized by surjectivity of the diagonal and holds for monomorphisms.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry

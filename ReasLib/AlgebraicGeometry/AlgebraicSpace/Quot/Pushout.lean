/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.TypeValued.PushoutComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.FinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Pushout comparison imports for Quot

This module re-exports the pushout comparison for set-valued presheaves, which
sends a section on the fourth vertex of a commutative square to a pair of
sections agreeing on the common source. It brings this comparison together
with imports for finitely presented quotients, morphisms of algebraic spaces
locally of finite presentation, and affine morphisms and thickenings of schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Quot

end AlgebraicGeometry.AlgebraicSpace.Quot

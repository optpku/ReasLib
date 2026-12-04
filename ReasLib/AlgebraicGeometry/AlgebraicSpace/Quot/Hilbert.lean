/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Tensor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Cohomology.FieldFiber
public import ReasLib.CategoryTheory.Monoidal.InvertiblePower
public import ReasLib.RingTheory.Polynomial.Numerical
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# Imports for Hilbert polynomials of Quot families

This module re-exports the Quot tensor setup and the passage from étale charts
of an algebraic space over a field to schemes over that field. It also exports
integral powers of tensor autoequivalences and numerical polynomials, described
by eventual expansions in the binomial basis.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open CategoryTheory.MonoidalCategory Opposite
open CategoryTheory.MonoidalCategory.InvertiblePower CategoryTheory.MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Quot

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Quot

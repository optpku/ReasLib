/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Complement
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.UniformizerRoot
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.RegularCartierExtension
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic

/-!
# Normalization and tame ramification along divisors

This module gathers the ingredients for studying normalization in covers of
the complement of an effective Cartier divisor. It brings together scheme
normalization, reduced closed subschemes, Cartier divisor complements, and
finite locally free morphisms, alongside the imports for tame ramification
and étale neighborhoods.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

@[expose] public section

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.FiniteEtale

variable {X D : Scheme.{u}} [IsLocallyNoetherian X] (i : D ⟶ X)
variable  [Scheme.Regular D]

end AlgebraicGeometry.Scheme.FiniteEtale

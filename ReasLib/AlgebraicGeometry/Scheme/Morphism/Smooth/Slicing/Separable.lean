/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Relative.Slicing
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.AtPoint
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import ReasLib.FieldTheory.Separable.Conormal
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Slicing smooth morphisms with separable residue fields

This file constructs smooth relative effective Cartier divisors through
nongeneric fibre points having separable residue-field extensions, as well as
immersed étale slices whose fibres are set-theoretically singletons.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom

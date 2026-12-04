/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.Flat
public import ReasLib.AlgebraicGeometry.Scheme.OverField

/-!
# Imports for models of scheme-theoretic images

This module re-exports ideal sheaves and flat base change for scheme
morphisms, which enter the study of scheme-theoretic images. It also
re-exports finite-type morphisms, discrete valuation rings, and the
slice-category description of schemes over a field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom

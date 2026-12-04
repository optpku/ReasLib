/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import ReasLib.AlgebraicGeometry.Curve.StableOfGenus
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Stable
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Basic

/-!
# Stable reduction for curves

This module collects the prerequisites for stable reduction: stable families of
a prescribed genus, base change of schemes along field extensions, and
properness of locally projective morphisms. It also re-exports the algebra of
separable field extensions, integral closures, and extensions of discrete
valuation rings.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Curve

end AlgebraicGeometry.Curve

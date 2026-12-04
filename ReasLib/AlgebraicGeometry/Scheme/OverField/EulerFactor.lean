/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.LinearAlgebra.Determinant.EulerFactor
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.FiniteField
public import ReasLib.AlgebraicGeometry.Scheme.Etale.ClosedPointFrobenius

/-!
# Imports for local Euler factors over finite fields

This module reexports determinant Euler factors of finite projective
endomorphisms and substitution of a power of the variable in formal power
series. It also provides the degree of a finite field over its prime field and
the action of geometric Frobenius on étale and derived stalks at closed points.
-/

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry

universe u v

noncomputable section

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]
variable {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

end AlgebraicGeometry.SchemeOverField

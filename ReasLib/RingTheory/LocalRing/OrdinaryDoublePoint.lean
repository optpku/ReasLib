/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Order

/-!
# Ordinary double point rings

`IsOrdinaryDoublePointRing k A` expresses that the `k`-algebra `A` is isomorphic
to a quotient of a two-variable formal power series ring over a finite separable
extension of `k`. The defining series has order two and its quadratic initial form
is nondegenerate.

The module also defines equivalence of coefficient-field and binary-quadratic pairs
by transport along a `k`-algebra isomorphism of coefficient fields, change of basis,
and scaling by a unit.
-/

@[expose] public section

noncomputable section

universe u

open MvPowerSeries QuadraticMap

/-- The homogeneous quadratic series `a * X 0 ^ 2 + b * X 0 * X 1 + c * X 1 ^ 2`. -/
def MvPowerSeries.quadraticSeries {k : Type u} [CommRing k] (a b c : k) :
    MvPowerSeries (Fin 2) k :=
  C a * X (0 : Fin 2) ^ 2 + C b * (X (0 : Fin 2) * X (1 : Fin 2)) + C c * X (1 : Fin 2) ^ 2

/-- The binary quadratic form `a * x ^ 2 + b * x * y + c * y ^ 2` on `Fin 2 → k`. -/
def binaryQuadratic {k : Type u} [CommRing k] (a b c : k) : QuadraticForm k (Fin 2 → k) :=
  a • proj (0 : Fin 2) 0 + b • proj (0 : Fin 2) 1 + c • proj (1 : Fin 2) 1

/-- A power series has initial term of degree two equal to a nondegenerate binary quadratic. -/
def MvPowerSeries.hasNondegenerateQuadraticInitial {k : Type u} [Field k]
    (f : MvPowerSeries (Fin 2) k) (a b c : k) : Prop :=
  f.order = 2 ∧ homogeneousComponent 2 f = quadraticSeries a b c ∧
    (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ (binaryQuadratic a b c).Nondegenerate

/-- A ring is presented by a finite separable power-series quotient with nondegenerate quadratic
initial term. -/
def IsOrdinaryDoublePointRing (k : Type u) (A : Type u)
    [Field k] [CommRing A] [Algebra k A] : Prop :=
  ∃ (k' : Type u) (_ : Field k') (_ : Algebra k k') (f : MvPowerSeries (Fin 2) k')
    (a b c : k'),
    FiniteDimensional k k' ∧ Algebra.IsSeparable k k' ∧
      hasNondegenerateQuadraticInitial f a b c ∧
        Nonempty ((MvPowerSeries (Fin 2) k' ⧸ Ideal.span {f}) ≃ₐ[k] A)

/-- Two pairs `(k', q)` of finite separable coefficient fields and binary quadratics over `k`
are equivalent when a `k`-algebra equivalence of coefficient fields carries one form to a unit
multiple of a form equivalent to the other. -/
def binaryQuadratic.EquivalentPair (k k₁ k₂ : Type u)
    [Field k] [Field k₁] [Field k₂] [Algebra k k₁] [Algebra k k₂]
    (a₁ b₁ c₁ : k₁) (a₂ b₂ c₂ : k₂) : Prop :=
  ∃ (e : k₁ ≃ₐ[k] k₂) (u : k₂ˣ),
    Equivalent (binaryQuadratic (e a₁) (e b₁) (e c₁))
      ((u : k₂) • binaryQuadratic a₂ b₂ c₂)


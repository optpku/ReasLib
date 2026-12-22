/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# Unramified adelic GL₂ cusp forms

Functions `GL (Fin 2) A → Λ` that are right `GL (Fin 2) K`-invariant, left
`GL (Fin 2) O`-invariant, and have vanishing unipotent sums over `A / K`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme Matrix
open Finset

noncomputable section

universe u v

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]
variable {Λ : Type v} [Ring Λ]
variable (X : SchemeOverField k)
variable [Curve X] [Smooth X.hom]  [GeometricallyIrreducible X.hom]

/-- A finite set `s` is a complete set of representatives for the quotient `A / U`. -/
def IsCompleteReps {A : Type u} [AddGroup A] (U : AddSubgroup A) (s : Finset A) : Prop :=
  ∀ a : A, ∃! b : A, b ∈ s ∧ a - b ∈ U

/-- Unfold the complete-representatives condition. -/
theorem isCompleteReps_iff {A : Type u} [AddGroup A] (U : AddSubgroup A) (s : Finset A) :
    IsCompleteReps U s ↔ ∀ a : A, ∃! b : A, b ∈ s ∧ a - b ∈ U := Iff.rfl

namespace UnramifiedCuspForm

variable [Fintype k] [Invertible (ringChar k : Λ)]

end UnramifiedCuspForm

end AlgebraicGeometry.SchemeOverField

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Module.DifferentialOperator.Basic
public import ReasLib.LinearAlgebra.ExteriorPower.Forms
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Exterior-Power de Rham Differential Families

This leaf owns the algebraic data shared by de Rham constructions built from
an arbitrary derivation.  It separates the de Rham formulas from the
square-zero condition, so results such as the first-order bound can depend on
only the hypotheses they actually use.

@stack 0G34
@stack 07HY
@stack 0FKG
-/

@[expose] public section

universe u v

namespace DifferentialOperator.DeRham

section

variable {R : Type u} {S : Type v} {M : Type v}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]

/-- A family of degree-raising `R`-linear maps on the exterior-power terms of an `S`-module. -/
@[stacks 0G34]
abbrev Family
    (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
    (M : Type v) [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M] :=
  ∀ p : ℕ, exteriorPower.form.Hom R S M M p (p + 1)

variable {N : Type v}
variable [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]

/-- The exact `p`-form `D b₁ ∧ ... ∧ D bₚ` associated to a derivation.  In degree zero this is
the unit of `S`. -/
@[stacks 0FKG]
def exactForm (D : Derivation R S M) :
    (p : ℕ) → (Fin p → S) → exteriorPower.form S M p
  | 0 => fun _ ↦ (1 : S)
  | 1 => fun b ↦ D (b 0)
  | p + 2 => fun b ↦ exteriorPower.ιMulti S (p + 2) fun i ↦ D (b i)

/-- The basic `p`-form `b₀ D b₁ ∧ ... ∧ D bₚ` associated to a derivation. -/
@[stacks 0FKG]
def basicForm (D : Derivation R S M) (p : ℕ) (b₀ : S) (b : Fin p → S) :
    exteriorPower.form S M p :=
  b₀ • exactForm D p b

/-- The single degree-uniform formula satisfied by a de Rham family extending a derivation. -/
@[stacks 0G34]
structure SatisfiesFormula (D : Derivation R S M) (δ : Family R S M) :
    Prop where
  /-- The differential sends `b₀ D b₁ ∧ ... ∧ D bₚ` to
  `D b₀ ∧ D b₁ ∧ ... ∧ D bₚ` in every degree. -/
  basic (p : ℕ) (b₀ : S) (b : Fin p → S) :
    δ p (basicForm D p b₀ b) = exactForm D (p + 1) (Fin.cons b₀ b)

/-- Construct a de Rham formula witness from its defining basic-form identity. -/
def SatisfiesFormula.ofBasic {D : Derivation R S M} {δ : Family R S M}
    (hbasic : ∀ (p : ℕ) (b₀ : S) (b : Fin p → S),
      δ p (basicForm D p b₀ b) = exactForm D (p + 1) (Fin.cons b₀ b)) :
    SatisfiesFormula D δ :=
  { basic := hbasic }

namespace SatisfiesFormula

end SatisfiesFormula

/-- Consecutive maps in a degree-raising exterior-power family compose to zero. -/
@[stacks 0G34]
def SquaresToZero (δ : Family R S M) : Prop :=
  ∀ p : ℕ, (δ (p + 1)).comp (δ p) = 0

/-- A de Rham differential family is a family satisfying the exterior-power formulas and the
square-zero relation. -/
@[stacks 0G34]
structure IsDifferential (D : Derivation R S M) (δ : Family R S M) : Prop where
  /-- The family satisfies the degreewise exterior-power de Rham formulas. -/
  formula : SatisfiesFormula D δ
  /-- The family is a differential: consecutive maps compose to zero. -/
  square_zero : SquaresToZero δ

/-- Construct a differential witness from the de Rham formula and square-zero conditions. -/
def IsDifferential.ofFormula {D : Derivation R S M} {δ : Family R S M}
    (hformula : SatisfiesFormula D δ) (hsquare_zero : SquaresToZero δ) :
    IsDifferential D δ :=
  { formula := hformula
    square_zero := hsquare_zero }

end

end DifferentialOperator.DeRham

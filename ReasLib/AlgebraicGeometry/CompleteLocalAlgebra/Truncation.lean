/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.CompleteLocalAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Maximal-adic truncations of complete local algebras -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor IsLocalRing

noncomputable section

universe u

namespace AlgebraicGeometry.CompleteLocalSAlgebra

variable {S : Scheme.{u}}

/-- Spectrum of the order-`N` maximal-adic truncation `R ⧸ m ^ N`. -/
def powSpec (R : CompleteLocalSAlgebra S) (N : ℕ) : Scheme.{u} :=
  Spec (.of (R.carrier ⧸ maximalIdeal R.carrier ^ N))

/-- Structure morphism `Spec(R ⧸ m ^ N) ⟶ S` of an order-`N` truncation. -/
def powToS (R : CompleteLocalSAlgebra S) (N : ℕ) : R.powSpec N ⟶ S :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R.carrier ^ N))) ≫ R.toS

/-- Restriction morphism `Spec(R ⧸ m ^ N) ⟶ Spec(R)` in `Over S`. -/
def powOverHom (R : CompleteLocalSAlgebra S) (N : ℕ) :
    Over.mk (R.powToS N) ⟶ Over.mk R.toS :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R.carrier ^ N)))) rfl

end AlgebraicGeometry.CompleteLocalSAlgebra


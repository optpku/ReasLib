/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.Over
public import ReasLib.Algebra.Ring.CharZero.ULift
public import ReasLib.AlgebraicGeometry.Scheme.EtaleEquivalenceRelation

/-!
# Affine line modulo integer translation

The affine line over a characteristic-zero field carries the translation action of
`ℤ`, with étale equivalence relation `R = ∐_{n : ℤ} U` and `j(n, x) = (x + n, x)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits AffineSpace
open AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AffineLineQuotient

/-- The base scheme `S = Spec k`. -/
abbrev base (k : Type u) [Field k] [CharZero k] : Scheme.{u} :=
  Spec (CommRingCat.of k)

/-- The affine line `U = 𝔸¹_k` as a scheme over `S`. -/
def cover (k : Type u) [Field k] [CharZero k] : Over (base k) :=
  asOver (𝔸(ULift.{u} (Fin 1); base k)) (base k)

/-- Translation by `n` on the underlying affine line, sending a point `x` to `x + n`. -/
abbrev translateLeft (k : Type u) [Field k] [CharZero k] (n : ℤ) :
    𝔸(ULift.{u} (Fin 1); base k) ⟶ 𝔸(ULift.{u} (Fin 1); base k) :=
  homOfVector (𝔸(ULift.{u} (Fin 1); base k) ↘ base k) fun i : ULift.{u} (Fin 1) ↦
    coord (base k) i + (n : Γ(𝔸(ULift.{u} (Fin 1); base k), ⊤))

/-- Translation by `n` as an automorphism of the affine line over `S`. -/
def translate (k : Type u) [Field k] [CharZero k] (n : ℤ) : cover k ⟶ cover k :=
  (translateLeft k n).asOver (base k)

/-- The `n`-th summand of the relation scheme is a copy of the affine line. -/
def relationComponent (k : Type u) [Field k] [CharZero k] : ℤ → Over (base k) :=
  fun _ ↦ cover k

/-- The component of `j` on the summand indexed by `n` is `(x ↦ x + n, id)`. -/
def relationComponentHom (k : Type u) [Field k] [CharZero k] (n : ℤ) :
    relationComponent k n ⟶ cover k ⨯ cover k :=
  prod.lift (translate k n) (𝟙 (cover k))

/-- The relation scheme `R = ∐_{n : ℤ} U` as an object over `S`. -/
def relationOver (k : Type u) [Field k] [CharZero k] : Over (base k) :=
  ∐ relationComponent k

/-- The morphism `j : R ⟶ U ×_S U`, whose `n`-th component is `(x ↦ x + n, id)`. -/
def relationHom (k : Type u) [Field k] [CharZero k] :
    relationOver k ⟶ cover k ⨯ cover k :=
  Sigma.desc (relationComponentHom k)

/-- The pre-relation on `U` over `S` with source `R` and defining map `j`. -/
def preRelation (k : Type u) [Field k] [CharZero k] : PreRelation (cover k) :=
  PreRelation.ofHom (relationHom k)

end AlgebraicGeometry.AlgebraicSpace.AffineLineQuotient

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Irreducible

/-!
# Matrix representations of groups

A homomorphism from a group to the general linear group over a commutative
ring acts linearly on the module of coordinate vectors. Two matrix
representations are conjugate if one is obtained from the other by conjugating
every matrix by the same invertible matrix.

Over a field, absolute irreducibility means that the linear representation
obtained by extending scalars to an algebraic closure is irreducible.
-/

@[expose] public section

noncomputable section

universe u v w

open Matrix

namespace Matrix.GeneralLinearGroup

/-- Two `GL n R`-valued representations of a group are conjugate when they differ by inner automorphism of `GL n R`. -/
def IsConjugate {G : Type u} {n : Type v} {R : Type w}
    [Group G] [DecidableEq n] [Fintype n] [CommRing R]
    (ρ σ : G →* GL n R) : Prop :=
  ∃ g : GL n R, ρ = (MulAut.conj g).toMonoidHom.comp σ

/-- The `R[G]`-representation on `n → R` attached to a `GL n R`-valued monoid homomorphism. -/
def toRepresentation {G : Type u} {n : Type v} {R : Type w}
    [Group G] [DecidableEq n] [Fintype n] [CommRing R]
    (ρ : G →* GL n R) : Representation R G (n → R) :=
  (Units.coeHom ((n → R) →ₗ[R] (n → R))).comp (toLin.toMonoidHom.comp ρ)

/-- A `GL n k`-valued representation is absolutely irreducible after scalar extension to an algebraic closure. -/
def IsAbsolutelyIrreducible {G : Type u} {n : Type v} {k : Type w}
    [Group G] [DecidableEq n] [Fintype n] [Field k]
    (ρ : G →* GL n k) : Prop :=
  Representation.IsIrreducible
    (toRepresentation ((map (algebraMap k (AlgebraicClosure k))).comp ρ))

end Matrix.GeneralLinearGroup

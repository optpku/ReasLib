/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.OrzechProperty
public import ReasLib.LinearAlgebra.QuotientByIdeal.QuotientRing
public import ReasLib.RingTheory.Ideal.Nakayama.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Finite projective modules modulo a Jacobson-radical ideal

@stack 0BC6

An isomorphism between finite projective modules can be detected and lifted after reduction
modulo an ideal contained in the Jacobson radical.
-/

universe u v w

variable {R : Type u} [CommRing R]
variable {P : Type v} [AddCommGroup P] [Module R P]
variable {P' : Type w} [AddCommGroup P'] [Module R P']

open scoped Pointwise


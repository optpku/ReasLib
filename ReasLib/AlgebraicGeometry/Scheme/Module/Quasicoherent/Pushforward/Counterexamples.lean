/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.DoubleAlong
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.DoubleAlong.QuasiSeparated
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Counterexamples for quasi-coherent pushforwards
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open MvPolynomial
open scoped AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

namespace pushforward

namespace InfiniteCoproduct

/-- The infinite disjoint union of copies of `Spec ℤ`, indexed by `ℕ`. -/
def scheme : Scheme.{u} :=
  ∐ fun _ : ULift.{u} ℕ ↦ Spec (.of (ULift.{u} ℤ))

/-- The fold morphism from the infinite coproduct of copies of `Spec ℤ` onto `Spec ℤ`. -/
def hom : scheme ⟶ Spec (.of (ULift.{u} ℤ)) :=
  Sigma.desc fun _ ↦ 𝟙 (Spec (.of (ULift.{u} ℤ)))

end InfiniteCoproduct

namespace GluedCopies

/-- The polynomial variables `t`, `z`, and `x n` for `n : ℕ` standing for `x_{n+1}`. -/
inductive Vars
  | t
  | z
  | x : ℕ → Vars
  deriving DecidableEq

variable (k : Type u) [Field k]

/-- The ideal of relations `(t ^ (n + 1) * x n ^ (n + 1) * z)` in `k[t, z, x n]`. -/
def relIdeal : Ideal (MvPolynomial Vars k) :=
  Ideal.span (Set.range fun n : ℕ ↦ X (.t) ^ (n + 1) * X (.x n) ^ (n + 1) * X (.z))

/-- The coordinate ring
`A = k[t, z, x n] ⧸ (t ^ (n + 1) * x n ^ (n + 1) * z)`. -/
abbrev ring : Type u := MvPolynomial Vars k ⧸ relIdeal k

/-- The affine scheme `Y = Spec A`. -/
def affine : Scheme.{u} := Spec (CommRingCat.of (ring k))

/-- The global section of `affine` corresponding to the image of `x n` in `ring`. -/
def xSection (n : ℕ) : Γ(affine k, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (ring k))).inv
    (Ideal.Quotient.mk (relIdeal k) (X (.x n)))

/-- The open subscheme `V = ⋃ D(x n)` of `affine`. -/
def overlap : (affine k).Opens :=
  ⨆ n : ℕ, (affine k).basicOpen (xSection k n)

end GluedCopies

end pushforward

end AlgebraicGeometry.Scheme.Modules

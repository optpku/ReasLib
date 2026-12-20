/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.RingTheory.Ideal.Span
public import ReasLib.AlgebraicGeometry.Scheme.OverSpec
public import ReasLib.AlgebraicGeometry.Scheme.EtaleEquivalenceRelation

/-!
# Infinite product étale equivalence relation

This module records the affine cover `Spec(ℕ → k)` over `Spec k` and the étale equivalence
relation obtained by attaching off-diagonal copies of `Spec k` to the relative diagonal.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.InfiniteProduct

/-- The infinite product ring `ℕ → k`. -/
abbrev productRing (k : Type u) [Field k] : Type u := ℕ → k

/-- The pairs of distinct natural numbers indexing off-diagonal copies of `S`. -/
abbrev offDiagonal : Type := { p : ℕ × ℕ // p.1 ≠ p.2 }

/-- The index type of the relation scheme: the diagonal summand together with an
off-diagonal copy of `S` for each `n ≠ m`. -/
abbrev relationIndex : Type := Option offDiagonal

/-- The relation index is `u`-small, so the coproduct of relation summands exists in `Scheme`. -/
instance instSmallRelationIndex : Small.{u} relationIndex := inferInstance

/-- The base scheme `S = Spec(k)`. -/
abbrev base (k : Type u) [Field k] : Scheme.{u} := Spec (CommRingCat.of k)

/-- The structure morphism of the infinite product, induced by the constant algebra map. -/
def productAlgebraMap (k : Type u) [Field k] :
    CommRingCat.of k ⟶ CommRingCat.of (productRing k) :=
  CommRingCat.ofHom (algebraMap k (productRing k))

/-- The scheme `U = Spec(ℕ → k)` over `S = Spec(k)`. -/
def cover (k : Type u) [Field k] : Over (base k) :=
  OverSpec.affine (productAlgebraMap k)

/-- The open-and-closed immersion `f_n : S ⟶ U` induced by the projection `pr_n : A → k`. -/
def immersion (k : Type u) [Field k] (n : ℕ) : base k ⟶ (cover k).left :=
  Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ℕ ↦ k) n))

/-- Each projection `pr_n` defines a closed immersion `f_n : S ⟶ U`. -/
instance instIsClosedImmersion_immersion (k : Type u) [Field k] (n : ℕ) :
    IsClosedImmersion (immersion k n) :=
  IsClosedImmersion.spec_of_surjective _ (Function.surjective_eval n)

/-- The `i`-th summand of the relation scheme: the cover on the diagonal index, and a copy of
`S` on each off-diagonal index. -/
def relationComponent (k : Type u) [Field k] : relationIndex → Over (base k)
  | none => cover k
  | some _ => Over.mk (𝟙 (base k))

/-- The relation scheme `R = U ⨿ ∐_{n ≠ m} S` as an object over `S`. -/
def relationOver (k : Type u) [Field k] : Over (base k) :=
  ∐ relationComponent k

/-- The open point `u_n ∈ |U|` corresponding to the immersion `f_n`. -/
def openPoint (k : Type u) [Field k] (n : ℕ) : (cover k).left :=
  immersion k n (IsLocalRing.closedPoint k)

/-- The ideal of finitely supported sequences in the infinite product. -/
def finiteSupportIdeal (k : Type u) [Field k] : Ideal (ℕ → k) :=
  Ideal.span (Set.range fun n : ℕ ↦ Pi.single n (1 : k))

end AlgebraicGeometry.AlgebraicSpace.InfiniteProduct

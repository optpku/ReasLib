/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Sites.Continuous

@[expose] public section

universe w v u v' u'

namespace CategoryTheory.Sigma

open Opposite

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
variable (J : ∀ i, GrothendieckTopology (C i))

/-- A sieve on a disjoint union covers when its restriction to its component covers. -/
def coveringSieves (X : Σ i, C i) : Set (Sieve X) :=
  {S | S.functorPullback (incl X.1) ∈ J X.1 X.2}

variable (A : Type u') [Category.{v'} A]

variable {A}

/-- The restriction map of the componentwise glued presheaf. -/
def glueMap (F : ∀ i, Sheaf (J i) A) :
    ∀ {X Y : Σ i, C i}, (Y ⟶ X) →
      ((F X.1).obj.obj (op X.2) ⟶ (F Y.1).obj.obj (op Y.2))
  | _, _, SigmaHom.mk f => (F _).obj.map f.op

variable (A)

end CategoryTheory.Sigma

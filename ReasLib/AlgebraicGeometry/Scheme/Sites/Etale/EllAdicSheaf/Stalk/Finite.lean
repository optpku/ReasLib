/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf.Stalk
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# Context for finiteness of ℓ-adic stalks

The local context fixes an integral ℓ-adic sheaf on a Noetherian scheme, with
abelian sheafification on the small étale site and weak sheafification on
slices of small étale sites. The public imports provide the stalk
constructions and the module theory of direct sums, change of rings, modules
over `ZMod`, and finite generation.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open scoped Pointwise

universe u

namespace AlgebraicGeometry.Scheme.Etale.ZEllSheaf

variable {X : Scheme.{u}} [IsNoetherian X] {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
  HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]
variable (F : ZEllSheaf X ℓ)

noncomputable section

end

end AlgebraicGeometry.Scheme.Etale.ZEllSheaf

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf.Eventual
public import stacks_project.Chap59.Lemma_59_82_1

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale

universe u

variable {X : Scheme.{u}} {ℓ : ℕ} [Fact (Nat.Prime ℓ)] [IsNoetherian X]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
  HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]

/- Compatibility for the eventual-value construction: on a Noetherian scheme X, an inverse system {G_n}_{n ≥ 1} of
constructible ZMod (ℓ^n)-modules whose reductions G_n / ℓ^k G_n are eventually
constant for every k ≥ 1 has eventual values F_k assembling into a ℤ_[ℓ]-sheaf. -/


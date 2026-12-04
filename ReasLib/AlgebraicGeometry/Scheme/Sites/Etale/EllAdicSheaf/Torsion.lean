/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf.Rational
public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Stalk context for ℓ-adic torsion

This module brings together stalks and rationalization of integral ℓ-adic
sheaves with the theory of torsion modules. The local stalk context assumes
a Noetherian scheme, a prime ℓ, and the abelian sheafification hypotheses for
the small étale site and its slices.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace AlgebraicGeometry.Scheme.Etale.ZEllSheaf

section Stalk

variable {X : Scheme.{u}} [IsNoetherian X] {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
  HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]

end Stalk

end AlgebraicGeometry.Scheme.Etale.ZEllSheaf

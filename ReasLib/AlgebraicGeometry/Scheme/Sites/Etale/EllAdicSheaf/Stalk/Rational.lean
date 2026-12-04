/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf.Stalk.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf.Constructible
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Rational stalks of ℓ-adic sheaves

This module brings together the integral ℓ-adic stalk framework, stagewise
constructibility on the small étale site, and the finite-dimensional linear
algebra used to study stalks with rational coefficients.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory

namespace AlgebraicGeometry.Scheme.Etale.ZEllSheaf

variable {X : Scheme.{u}} [IsNoetherian X] {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]

end AlgebraicGeometry.Scheme.Etale.ZEllSheaf

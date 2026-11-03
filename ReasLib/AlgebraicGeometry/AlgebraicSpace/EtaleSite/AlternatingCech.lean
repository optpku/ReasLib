/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Koszul

/-!
# Alternating Čech complex of a surjective étale morphism of algebraic spaces

The alternating Čech complex associated to a surjective étale morphism
`f : U ⟶ X` and an abelian sheaf `F` on `X_étale` is the cochain complex of Hom
groups `Hom(K^0, F) ⟶ Hom(K^1, F) ⟶ ⋯` in `Ab(X_étale)`, where
`K^n = ∧^{n+1} (f_! ℤ̲)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace

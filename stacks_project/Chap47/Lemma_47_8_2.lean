/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.DerivedTorsionColimit
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

/- Lemma 47.8.2 (1): if `I` is finitely generated, then the underlying derived `A`-module
of `RΓ_I(K)` is a homotopy colimit of the canonical system
`RHom_A(A / I ^ (n + 1), K)`. -/

/- Lemma 47.8.2 (2): for every `q : ℤ`, the `q`th cohomology module of `RΓ_I(K)` is
isomorphic to the colimit of the modules
`Ext_A^q(A / I ^ (n + 1), K) = H^q(RHom_A(A / I ^ (n + 1), K))`. -/


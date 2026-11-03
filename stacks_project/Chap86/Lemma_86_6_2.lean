/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.BaseChange.Unit
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

universe u

/- Lemma 86.6.2: in cartesian diagram 86.4.0.1 of algebraic spaces over a scheme S,
the whiskered units 1 ⋆ η_f : L(g')^* ⟶ L(g')^* ∘ a ∘ Rf_* and
η_{f'} ⋆ 1 : L(g')^* ⟶ a' ∘ Rf'_* ∘ L(g')^* agree after
α = DerivedBaseChange.map fAdj f'Adj baseChangeIso.symm (86.4.1.1) and
β = map (Cohomology on Sites, Remark 21.19.3). Here 1 ⋆ η_f is the left unitor
inverse followed by whiskerRight of fAdj.unit, and η_{f'} ⋆ 1 is the right unitor
inverse followed by whiskerLeft of f'Adj.unit. Equivalently the square of
natural transformations commutes. -/


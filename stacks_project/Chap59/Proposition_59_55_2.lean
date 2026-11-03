/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FinitePushforward
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open AlgebraicGeometry AlgebraicGeometry.Scheme

@[expose] public section

noncomputable section

universe u

/- Proposition 59.55.2 (1): for a finite morphism `f : X ⟶ Y` and a geometric
point `ybar : Spec k ⟶ Y`, the small-étale stalk of `f_* F` at `ybar` is the
product of the stalks of `F` at the `Spec k`-points of `X` over `ybar`. -/

/- Proposition 59.55.2 (2): for a finite morphism `f : X ⟶ Y` and a geometric
point `ybar : Spec k ⟶ Y`, the small-étale stalk of `f_* F` at `ybar` is the
direct sum of the stalks of `F` at the `Spec k`-points of `X` over `ybar`. -/

/- Proposition 59.55.2 (3): for a finite morphism `f : X ⟶ Y` and every
abelian étale sheaf `F` on `X`, the higher direct images `R^q f_* F` vanish
for `q ≥ 1`. -/


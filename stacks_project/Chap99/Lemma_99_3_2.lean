/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.HomFunctor.Fpqc

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite

noncomputable section

universe u

open AlgebraicGeometry.AlgebraicSpace.Modules

/- Lemma 99.3.2: in Situation 99.3.1 the functor `Hom(F, G)` on `(Sch/B)ᵒᵖ`
satisfies the sheaf property for the fpqc topology. -/

/- Compatible families of maps `F_{T_i} ⟶ G_{T_i}` on an fpqc covering of
schemes over `B` glue uniquely to a map `F_T ⟶ G_T`. -/


/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Sheaf
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite

noncomputable section

universe u

/- Lemma 99.7.4 (1): in Situation 99.7.1 the functor `Q_{F/X/B}` on `(Sch/B)ᵒᵖ`
satisfies the sheaf property for the fpqc topology. -/

/- Compatible families of kernel-identified quotients of `F_{T_i}` on an fpqc
covering of schemes over `B` glue uniquely to a kernel-identified quotient of
`F_T`. -/

/- Lemma 99.7.4 (2): in Situation 99.7.1 the functor `Q^{fp}_{F/X/B}` on
`(Sch/B)ᵒᵖ` satisfies the sheaf property for the fpqc topology. -/

/- Compatible families of finitely presented kernel-identified quotients of
`F_{T_i}` on an fpqc covering of schemes over `B` glue uniquely to a finitely
presented kernel-identified quotient of `F_T`. -/


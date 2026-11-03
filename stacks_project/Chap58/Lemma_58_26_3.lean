/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Purity
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped ENat

universe u

namespace AlgebraicGeometry.Scheme

/- Lemma 58.26.3: if `f : X ⟶ S` is smooth, `S` is Noetherian, `U ⊂ X` is open,
the scheme-theoretic fibers satisfy `X_s = U_s` whenever the local ring at `s`
has depth at most `1`,
and `U_s` is dense in `X_s` for every `s`, then restriction
`FÉt_X ⥤ FÉt_U` along `U.ι` is an equivalence. -/

end AlgebraicGeometry.Scheme

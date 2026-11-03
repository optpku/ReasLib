/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Morita.ModelComparison
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u

/- Remark 36.18.4 (Uniqueness of dga) (1): for a qcqs scheme `X` over `Spec R`,
changing between the compatible `R`-linear DG models arising from K-injective perfect weak
generators `K` and `L` is derived tensoring with the relative cross-Hom bimodule `Hom(L, K)`. -/

/- Remark 36.18.4 (Uniqueness of dga) (2): the quasi-inverse change from the `L`-model
to the `K`-model is derived tensoring with the relative cross-Hom bimodule `Hom(K, L)`. -/


/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.Morita.ModelComparison
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory

universe u

/- Remark 75.17.5 (Uniqueness of dga) (1): for a qcqs algebraic space `X` over a ring
`R`, changing between the canonical `R`-linear DG models arising from K-injective
perfect weak generators `K` and `L` is derived tensoring with the relative cross-Hom
bimodule `Hom(L, K)`, which is the setup of Remark 22.37.10. -/

/- Remark 75.17.5 (Uniqueness of dga) (2): the quasi-inverse change from the `L`-model
to the `K`-model is derived tensoring with the relative cross-Hom bimodule `Hom(K, L)`. -/


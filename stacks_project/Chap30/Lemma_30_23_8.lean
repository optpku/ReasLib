/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.AssociatedGraded
import StacksCheckRecall

/- Lemma 30.23.8: for a Noetherian scheme `X`, a quasi-coherent ideal sheaf `I`, and
`F ∈ Coh(X, I)`, the graded quasi-coherent module `⨁ n, ker(F_{n+1} ⟶ F_n)` is finite type
over `⨁ n, I^n / I^(n + 1)`. The canonical owner is the scheme-level associated-graded theorem on
transition kernels. -/


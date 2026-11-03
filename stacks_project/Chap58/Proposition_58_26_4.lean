/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FormallySmooth
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.FormallySmooth
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped ENat

universe u

/- Proposition 58.26.4 (1): if `A → B` is a local homomorphism of Noetherian local rings,
`A` has depth at least `2`, `A → B` is formally smooth for the `m_B`-adic topology, and
`dim B > dim A`, then for any open `V ⊂ Y = Spec B` containing every prime `q ⊂ B` with
`q ∩ A ≠ m_A` and also containing the prime `m_A B`, restriction `FÉt_Y ⥤ FÉt_V` is an
equivalence. -/

/- Proposition 58.26.4 (2): under the same hypotheses, purity holds for `B`. -/


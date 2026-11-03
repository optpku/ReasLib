/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryHomology.AdjointFactorization.LeftDerived
import StacksCheckRecall

@[expose] public section

/-!
# Comparison-index homology for a morphism of fibered categories

The reusable construction is owned by the `AdjointFactorization` leaves in `ReasLib`.  This file
keeps the Chapter 21 source statement as a compact recall surface and distinguishes the universal
comparison from its projective computational model.
-/

open CategoryTheory

/- Lemma 21.40.3 (08PK): in Situation `21.38.3`, for an abelian sheaf `𝓕'` on `𝒞'` and `n ≥ 0`,
the `n`-th left derived lower shriek `L_n g_!(𝓕')` is canonically isomorphic to the sheaf attached
to `U ↦ H_n(𝓘_U, 𝓕'_U)`, where `𝓘_U` is the comparison indexing category. -/


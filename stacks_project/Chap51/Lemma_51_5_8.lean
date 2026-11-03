/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.SpectralSequence
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ModuleCat.SupportedOn

noncomputable section

universe u

/- Lemma 51.5.8: for specialization-stable subsets `T, T' ⊆ Spec(A)` and
`K ∈ D⁺(A)`, the spectral sequence with second page `H_T^p(H_T'^q(K))`
finitely abuts to `H_(T ∩ T')^(p + q)(K)`. -/


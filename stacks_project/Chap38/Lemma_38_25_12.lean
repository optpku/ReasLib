/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.FlatQuotient.CotangentSections
import StacksCheckRecall

@[expose] public section

open TopologicalSpace

universe u v

/- Lemma 38.25.12: let `A` be a local ring, `I : Ideal A`, and
`U : Opens (PrimeSpectrum A)` be quasi-compact. If `M / IM` is flat over `A / I` and `M`
is flat over `U`, then `M / I₂M` is flat over `A / I₂`, where
`I₂ = I.cotangentSectionsKernel U`. -/


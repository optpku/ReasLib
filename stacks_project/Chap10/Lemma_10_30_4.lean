/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.Spectrum.DenseRange
import StacksCheckRecall

/-!
# Dense spectrum maps out of a domain

@stack 00FJ
-/

@[expose] public section

/- Lemma 10.30.4 (Tag 00FJ): for a map out of a domain, injectivity, dense spectral range, and
membership of the generic point in the range are the three clauses of the canonical owner. -/

/- Named pairwise forms avoid `List.TFAE` indexing in downstream proofs. -/


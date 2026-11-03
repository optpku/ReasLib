/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.ZeroLocusCover
import StacksCheckRecall

@[expose] public section

universe u

/- Lemma 38.25.10: let `A` be a local domain that is not a field and let `S` be a set
of finitely generated ideals closed under products. If the union of the zero loci of the
ideals in `S` is the complement of the generic point of `PrimeSpectrum A`, then the
intersection of the ideals in `S` is zero. -/


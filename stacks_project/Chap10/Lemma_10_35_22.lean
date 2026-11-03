/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Spectrum.Prime.Jacobson.ConstructibleImage
import StacksCheckRecall

/-!
# Constructible images and closed-point traces

Lemma 10.35.22 combines the finite-type form of Chevalley's theorem over a Noetherian ring with
the canonical closed-point trace comparison for Jacobson spectra.  The two atomic owners are
recalled separately so downstream code can use either conclusion without unpacking a conjunction.

@stack 00GE
-/

@[expose] public section


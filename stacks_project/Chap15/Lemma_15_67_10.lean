/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude.RestrictionTensor
import StacksCheckRecall

/-!
# Lemma 15.67.10

@stack 0B66

The reusable theorem is stated for an explicit ring homomorphism in
`DerivedCategory.HasTorAmplitudeIn.tensor_restrictScalars`.
-/

@[expose] public section

open CategoryTheory
open scoped DerivedTensorProduct

universe u

/- Lemma 15.67.10: restricted derived tensor products add Tor-amplitude intervals. -/


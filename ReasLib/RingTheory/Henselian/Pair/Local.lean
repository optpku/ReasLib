/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Henselian.Henselization
public import ReasLib.RingTheory.Henselian.Pair.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pair Henselization of a local ring

The pair Henselization of `(A, maximalIdeal A)` is the canonical local-ring Henselization of `A`.

@stack 0A03
-/

@[expose] public section

open IsLocalRing
open RingPairCat

universe u

noncomputable section

namespace localRing_henselization

end localRing_henselization

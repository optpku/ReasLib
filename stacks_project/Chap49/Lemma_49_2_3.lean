/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.RelativeDualizing.Localization
import StacksCheckRecall

universe u v

open AlgebraicGeometry
open Algebra

/- Lemma 49.2.3 (1): if `A → B` factors through `Localization.Away f`, then
`ω_{B/A}` is canonically isomorphic to `ω_{B/Localization.Away f}`. -/

/- Lemma 49.2.3 (2): localizing `B` away from `g` identifies the localization of
`ω_{B/A}` with `ω_{Localization.Away g/A}`. -/

/- Lemma 49.2.3 (3): simultaneously localizing source and target identifies
`ω_{B_f/A_f}` with the localization of `ω_{B/A}` away from `algebraMap A B f`. -/


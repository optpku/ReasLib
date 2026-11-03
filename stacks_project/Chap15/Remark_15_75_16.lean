/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Duality.TorAmplitude
import StacksCheckRecall

/-!
# Remark 15.75.16 (0H81)

If `K` is perfect with Tor-amplitude `[a, b]`, its derived dual has Tor-amplitude
`[-b, -a]`.  The source-facing statement is owned by the narrow perfect-duality
Tor-amplitude leaf; no second `derivedDual` or projective-amplitude stack is introduced here.

@stack 0H81
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.DerivedCategory
open CategoryTheory.DerivedCategory.Perfect

namespace CategoryTheory.DerivedCategory.Perfect.Duality

end CategoryTheory.DerivedCategory.Perfect.Duality

end

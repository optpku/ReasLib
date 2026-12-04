/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.ContentIdeal.Finite
public import ReasLib.Algebra.Module.ContentIdeal.MittagLeffler
public import ReasLib.RingTheory.Flatness.MittagLeffler.Henselian
public import ReasLib.RingTheory.Valuation.Characterization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Content ideals and valuation rings

This module reexports the theory of finitely generated content ideals and of content
ideals in flat Mittag-Leffler modules. It also brings together the treatment of
Mittag-Leffler modules over henselian local rings and characterizations of valuation
rings, including the local Bézout domain criterion.
-/

@[expose] public section

universe u v w

namespace Module.Flat

end Module.Flat

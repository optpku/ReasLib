/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Tor
import StacksCheckRecall

/-!
# Eventual vanishing in ideal-power Tor systems

@stack 0911
-/

@[expose] public section

/- Lemma 15.27.3: in positive degree, maps between sufficiently separated
ideal-power Tor groups vanish uniformly for a finite module. -/

#check @CategoryTheory.DerivedCategory.IdealPower.torSystem


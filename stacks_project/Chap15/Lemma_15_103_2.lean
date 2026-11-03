/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Tor.Vanishing

/-!
# Lemma 15.103.2

@stack 0FXN
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.DerivedCategory.IdealPower
open CategoryTheory.DerivedCategory.IdealPower.Tor

universe u

/- Lemma 15.103.2 (0FXN): if `M` is finite over a Noetherian ring and `I` annihilates `N`,
then a positive ideal-power stage induces the zero map on every `Tor_p(-, N)`. -/

#check @UniformZero
#check @EventuallyZero
#check @subtypeTorMap


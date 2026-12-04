/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Category.ModuleCat.Tor.Independence

/-!
# Flat modules and Tor independence

This module re-exports Mathlib's basic theory of flat modules and the definition of Tor
independence for pairs of bundled modules over a commutative ring. Flatness means that tensoring
with the module is exact, and Tor independence means that the pair's Tor objects vanish in every
positive degree.
-/

@[expose] public section

universe u

namespace CategoryTheory.ModuleCat.Tor.IsIndependent

end CategoryTheory.ModuleCat.Tor.IsIndependent

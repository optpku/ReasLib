/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.RingTheory.LocalRing.Length
public import ReasLib.Algebra.Category.ModuleCat.Tor.Notation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tor vanishing for finite-length modules

@stack 00MJ

Vanishing against the residue field of a local ring propagates to every finite-length module in
the first variable. Composition-series and long-exact-sequence arguments remain proof details.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace CategoryTheory.ModuleCat.Tor

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

end CategoryTheory.ModuleCat.Tor

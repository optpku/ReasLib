/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Tor.Notation
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Module Tor and ideal quotients

This module re-exports notation for Tor of modules over a commutative ring,
along with the abelian category structure and projective objects of the module
category. It also re-exports the theory of mapping and pulling back ideals,
quotient rings by ideals, and the definitions of Noetherian rings and modules.
-/

@[expose] public section

open CategoryTheory
open scoped ModuleTor

universe u

namespace CategoryTheory.ModuleCat.Tor

end CategoryTheory.ModuleCat.Tor

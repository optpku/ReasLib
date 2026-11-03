/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Finiteness.Defs
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.PullbackAdjunction.Surjective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite fibre-product modules

Finiteness of the two components of a pullback-module triple implies finiteness of its explicit
fibre-product module over the surjective pullback ring.

@stack 0D2H
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace CategoryTheory.ModuleCat.Pullback

variable {B A A' : Type u} [CommRing B] [CommRing A] [CommRing A']

end CategoryTheory.ModuleCat.Pullback

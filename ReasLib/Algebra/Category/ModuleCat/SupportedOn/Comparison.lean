/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.BoundedComparison

/-!
# Derived comparison and Krull dimension imports

This module re-exports the bounded-below derived comparison imports for modules
with prescribed support together with the basic theory of Krull dimension, which
measures the lengths of chains of prime ideals.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

end CategoryTheory.ModuleCat.SupportedOn

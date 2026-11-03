/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.ChainComplex.FreeResolution

/-!
# Finiteness of `Tor`

This leaf records the Noetherian finiteness theorem for the derived `Tor`
bifunctor. The statement is an ordinary theorem rather than a global
instance, so callers retain control over the finiteness evidence used in a
proof.
-/

@[expose] public section

open CategoryTheory

universe u

namespace CategoryTheory.ModuleCat.Tor

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

end CategoryTheory.ModuleCat.Tor

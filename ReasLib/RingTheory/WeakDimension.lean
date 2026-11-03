/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FlatResolution
public import ReasLib.RingTheory.GlobalDimension.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Weak dimension of rings

Weak dimension is the uniform Tor-dimension bound on all modules.  This owner parallels
`HasGlobalDimensionLE`, while delegating the module-level invariant to the generic derived-tensor
API specialized to `ModuleCat`.

@stack 092D
-/

@[expose] public section

open CategoryTheory

universe u

variable (R : Type u) [CommRing R]


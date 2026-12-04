/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Injective and faithfully flat modules

This module re-exports the extension property for injective modules and Baer's criterion,
which tests that property on ideals. It also re-exports the characterization of faithfully
flat modules by preservation and reflection of exactness under tensor product, along with
Mathlib's cross-reference attributes.
-/

@[expose] public section

universe u

namespace Module.FaithfullyFlat

end Module.FaithfullyFlat

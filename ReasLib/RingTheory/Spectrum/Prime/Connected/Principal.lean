/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.CanonicalExistence
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Connectedness, ideal height, and adic completion

This module reexports topological connectedness, ideal height as measured by chains
of prime ideals, and module completion with respect to powers of an ideal. It also
reexports the canonical dualizing complex interface.
-/

@[expose] public section

universe u

open scoped ENat

namespace PrimeSpectrum

end PrimeSpectrum

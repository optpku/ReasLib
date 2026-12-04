/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Torsion.Free
public import ReasLib.RingTheory.Depth

/-!
# Torsion-free modules and depth

This module re-exports the theory of torsion-free modules and the definition
of module depth in terms of regular sequences in an ideal. It also exports
the specialization to the maximal ideal of a local ring.
-/

@[expose] public section

universe u v

open IsLocalRing
open scoped ENat

namespace Module.IsTorsionFree

end Module.IsTorsionFree

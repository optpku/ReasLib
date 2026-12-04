/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Regular.GRing
public import ReasLib.RingTheory.AdicCompletion.RigSmooth

/-!
# Background for rig-smooth algebraization

This module re-exports adic completion, G-rings, and rig-smoothness for algebras
and continuous ring homomorphisms. A G-ring is Noetherian and has regular completion
maps at all prime localizations. For an algebra to be rig-smooth, it must be
topologically of finite type and some power of the base ideal must annihilate
the first Ext group of the completed naive cotangent complex with coefficients
in every module over the algebra.
-/

@[expose] public section

universe u

namespace Algebra.RigSmooth

end Algebra.RigSmooth

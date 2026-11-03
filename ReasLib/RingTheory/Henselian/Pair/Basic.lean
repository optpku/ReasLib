/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.RingTheory.Henselian.Pair.Category
import Mathlib.Tactic.CrossRefAttribute

/-!
# Basic properties of pair Henselization

The canonical map to the Henselization of a commutative-ring pair is flat, extends the
distinguished ideal, and induces isomorphisms modulo all powers of that ideal.
-/

@[expose] public section

universe u

noncomputable section

namespace RingPairCat

variable (X : RingPairCat.{u}) [henselianPairInclusion.IsRightAdjoint]

end RingPairCat

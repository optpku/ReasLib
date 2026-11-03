/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak
import Mathlib.Tactic.CrossRefAttribute

/-!
# Weakly associated points of scheme modules

This file owns the stalkwise weakly-associated-point predicate and locus for a
module on a scheme. The definitions apply to every scheme module.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

open AlgebraicGeometry.RingedSpace

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules

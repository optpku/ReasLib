/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Module.LocalizedModule.AtPrime
public import ReasLib.RingTheory.CohenMacaulay.SerreCondition
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module

/-!
# Reflexive modules and depth

This leaf collects the reusable local-depth criteria for finite reflexive modules.  The primary
owners remain `Module.IsReflexive`, `moduleDepth`, and `Module.SerreConditionS`; the declarations
below connect those owners without introducing a second reflexive-module predicate.
-/

@[expose] public section

open Module
open LocalizedModule (AtPrime map)
open scoped ENat TensorProduct

universe u v w x

namespace LinearMap

end LinearMap

namespace Module.Dual

end Module.Dual

namespace Module.IsReflexive

end Module.IsReflexive

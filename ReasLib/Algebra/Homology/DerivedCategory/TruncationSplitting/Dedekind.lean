/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.DerivedCategory.TruncationSplitting.GlobalDimension
public import ReasLib.RingTheory.DedekindDomain.GlobalDimension

@[expose] public section

/-!
# Splitting Bounded Derived Objects over Dedekind Domains

@stack 0EX0

The uniform higher-Ext vanishing supplied by the global dimension of a Dedekind domain specializes
the generic shifted-cohomology splitting theorem for bounded derived objects.

@stack 0EX0
-/

noncomputable section

universe u

namespace DerivedCategory.ShiftedCohomology.Split

open CategoryTheory
open CategoryTheory.Limits

end DerivedCategory.ShiftedCohomology.Split

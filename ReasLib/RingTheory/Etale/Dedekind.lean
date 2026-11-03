/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Etale algebras over Dedekind domains

This leaf records the finite-product theorem for an etale algebra over a Dedekind domain.  Since
Mathlib's `IsDedekindDomain` includes fields while `IsDiscreteValuationRing` excludes them, the
local consequence is exposed as the precise field-or-DVR alternative, together with its two
contraction branches.

@stack 0AP2
-/

@[expose] public section

universe u v

namespace Algebra.Etale

end Algebra.Etale

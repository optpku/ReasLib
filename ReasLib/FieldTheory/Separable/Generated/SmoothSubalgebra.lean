/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.FieldTheory.Separable.Generated.Properties

/-!
# Smooth subalgebra models of separable field extensions

This leaf owns the reusable relation between separability in the
Stacks-project sense and smooth subalgebras with a fixed ambient fraction
field.  Finite-set and directed-family forms are included because they are
the natural downstream interface for approximation arguments.

@stack 037X
@stack 07BV
-/

@[expose] public section

namespace Algebra.IsSeparableOver

universe u v

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]

end Algebra.IsSeparableOver

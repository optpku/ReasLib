/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.Set.Countable
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Projective modules and ideal generation

This module re-exports Mathlib's theory of projective modules, including the
lifting property along surjections and the projectivity of free modules. It also
re-exports ideal generation via `Ideal.span`, countability of sets, and attributes
for external cross-references.
-/

@[expose] public section

universe u v

namespace Ideal

end Ideal

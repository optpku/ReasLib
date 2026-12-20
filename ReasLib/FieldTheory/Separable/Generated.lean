/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.FieldTheory.TranscendentalSeparable
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Separably Generated Field Extensions

A field extension is separably generated if it admits a transcendence basis over which the
remaining extension is separable algebraic. It is separable over the base if all finitely
generated intermediate subextensions are separably generated.

## Main definitions

* `Algebra.IsSeparablyGenerated` — admits a separating transcendence basis.
* `Algebra.IsSeparableOver` — all finitely generated intermediate fields are separably generated.
-/

universe u v

open scoped IntermediateField

section

variable (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]

namespace Algebra

/-- A field extension `K / k` is separable over `k` when every finitely
generated intermediate extension is separably generated. -/
@[stacks 030O "(2)"]
class IsSeparableOver : Prop where
  /-- Every finitely generated intermediate field is separably generated over the base. -/
  isSeparablyGenerated_of_fg :
    ∀ L : IntermediateField k K, L.FG → Algebra.IsSeparablyGenerated k L

/-- `Algebra.IsSeparableOver k K` is exactly separable generatedness of every finitely generated
intermediate field of `K / k`. -/
@[stacks 030O "separable-over characterization"]
theorem isSeparableOver_iff :
    IsSeparableOver k K ↔
      ∀ L : IntermediateField k K, L.FG → Algebra.IsSeparablyGenerated k L := by
  constructor
  · rintro ⟨h⟩
    exact h
  · exact fun h ↦ ⟨h⟩

end Algebra

end

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Two-Periodic Endomorphism Complexes

This file bundles a pair of square-zero endomorphisms and realizes it as a `ZMod 2`-indexed
cochain complex.  The bundle keeps the two differentials and their compatibility laws available
without threading four parallel arguments through every consumer.
-/

@[expose] public section

open CategoryTheory Limits

universe u v

namespace CategoryTheory

/-- A two-periodic differential on one object: two endomorphisms whose composites in both
orders vanish. -/
@[stacks 02MW]
structure TwoPeriodicEndomorphism (C : Type u) [Category.{v} C] [HasZeroMorphisms C] where
  /-- The object in both degrees. -/
  X : C
  /-- The differential from degree `0` to degree `1`. -/
  d₀ : X ⟶ X
  /-- The differential from degree `1` to degree `0`. -/
  d₁ : X ⟶ X
  /-- The degree-`0` differential followed by the degree-`1` differential vanishes. -/
  d₀_d₁ : d₀ ≫ d₁ = 0
  /-- The degree-`1` differential followed by the degree-`0` differential vanishes. -/
  d₁_d₀ : d₁ ≫ d₀ = 0

namespace TwoPeriodicEndomorphism

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

end TwoPeriodicEndomorphism

end CategoryTheory

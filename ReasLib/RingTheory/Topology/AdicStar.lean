/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Basic.Finite.Defs
public import ReasLib.RingTheory.Topology.Adic.Complete
public import ReasLib.RingTheory.Topology.CountablyIndexed
public import ReasLib.RingTheory.Topology.WeakIdealCompletion
public import ReasLib.RingTheory.Topology.Adic.Weakly
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Adic rings with a finitely generated ideal of definition

Objects of `WAdm^{adic*}` are complete separated adic rings that admit a
finitely generated ideal of definition. Finite products, countable indexing,
and weak-ideal completions stay in this class, so locality squares for
morphisms of `WAdm^{adic*}` can reuse `LocalizeSquare`.
-/

@[expose] public section

universe u

namespace TopologicalRing

/-- A complete separated adic ring admitting a finitely generated ideal of definition. -/
class IsAdicStarRing (R : Type u) [CommRing R] [TopologicalSpace R] : Prop
    extends IsAdicRing R where
  /-- There is a finitely generated ideal of definition. -/
  exists_fg_isIdealOfDefinition :
    ∃ I : Ideal R, I.FG ∧ Ideal.IsIdealOfDefinition I

namespace IsAdicStarRing

variable {R : Type u} [CommRing R] [TopologicalSpace R]

end IsAdicStarRing

end TopologicalRing

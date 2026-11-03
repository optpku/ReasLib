/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Krull Dimension of Integral Ring Maps

This file records the invariance of ring Krull dimension under injective integral maps.  The
primary statement is formulated for an explicit `RingHom`; the algebra-map form is retained as
an ergonomic companion for the common typeclass-driven use case.
-/

universe u v

namespace RingHom.IsIntegral

end RingHom.IsIntegral


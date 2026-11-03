/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.BaseChange.Bijective
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Directed finite-module approximation data

This leaf owns the concrete finite-module system attached to an approximation.
Its transition and limiting base-change maps are defined in the companion
`Approximation.Module.BaseChange` leaf.
-/

@[expose] public section

open scoped TensorProduct

universe u v w x y

noncomputable section

namespace Ring.DirectLimit.Algebra.Approximation

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-
The carrier universe of a stage module is independent of the universes of the
source and target rings.  It occurs only in the module-system fields, so the
universe linter cannot distinguish this required generality from a redundant
`max` expression.
-/

/- These projections preserve the historical `Module` API.  The generic
`ModuleSystem` projections are canonical and have higher priority when a
finite model is viewed through `toSystem`. -/

namespace Module

variable {f : R →+* S} {M : Type x} [AddCommGroup M] [_root_.Module S M]

end Module

end Ring.DirectLimit.Algebra.Approximation

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.Trace.Projective
public import ReasLib.RingTheory.Node.PowerMap
public import ReasLib.RingTheory.RingHom.Unramified
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.RingHom.Flat

@[expose] public section

universe u

noncomputable section

namespace NodeCoordinateRing

variable (k : Type u) [Field k]

/-- The finite affine dual of the target nodal ring for its explicit power algebra. -/
abbrev PowerDual (n m : ℕ+) :=
  @Module.Dual (Ring k) (Ring k) _ _ (powerAlgebra k n m).toModule

end NodeCoordinateRing

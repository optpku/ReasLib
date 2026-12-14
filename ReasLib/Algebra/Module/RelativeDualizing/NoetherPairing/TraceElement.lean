/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Module.RelativeDualizing.NoetherPairing
public import ReasLib.Algebra.Module.RelativeDualizing.TraceElement
public import ReasLib.RingTheory.Kaehler.NoetherDifferent

/-!
# Trace elements and the Noether different

This module gathers the trace-element imports for relative duality and the
flatness imports for the Noether pairing. Its exports include projective
module trace theory and the Noether different, which is obtained by mapping
the annihilator of the diagonal ideal along tensor multiplication.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace Algebra.RelativeDualizingModule

end Algebra.RelativeDualizingModule

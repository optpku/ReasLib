/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Invertible.Annihilator
public import ReasLib.Algebra.Module.RelativeDualizing.NoetherPairing.TraceElement
public import ReasLib.RingTheory.Kaehler.NoetherDifferent

/-!
# The Noether different and invertible modules

This module collects Picard group and ideal quotient theory together with the
trace-element interface for the Noether pairing. It exports the Noether
different of a commutative algebra, the image under tensor multiplication
of the annihilator of the diagonal ideal.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace Algebra.RelativeDualizingModule

end Algebra.RelativeDualizingModule

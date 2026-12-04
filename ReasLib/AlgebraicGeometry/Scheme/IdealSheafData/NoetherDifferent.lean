/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.RelativeDualizing.NoetherPairing.Invertible
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec

/-!
# The Noether different and ideal sheaves on affine spectra

This module re-exports the Noether different and the trace-element interface for the
relative dualizing module. It also exposes the construction of ideal sheaf data on
`Spec A` from an ideal of `A`, using the identification of `A` with the global
sections.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace Algebra.RelativeDualizingModule

end Algebra.RelativeDualizingModule

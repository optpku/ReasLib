/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Hilbert.AddPoint
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Descent

/-!
# Hilbert points and descent of smoothness

This module re-exports the graph of a section in the base-changed ambient scheme and
the ideal sheaf of that graph, used when adding a point to a relative effective
divisor. It also exports the scheme-theoretic API for descent of smoothness,
including flat descent and descent of finite presentation.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Hilbert

end AlgebraicGeometry.Hilbert

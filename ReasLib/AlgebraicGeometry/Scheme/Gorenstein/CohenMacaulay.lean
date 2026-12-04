/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Gorenstein
public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay
public import ReasLib.RingTheory.Gorenstein.CohenMacaulay

/-!
# Gorenstein and Cohen-Macaulay schemes

This module re-exports the definitions of Gorenstein and Cohen-Macaulay schemes
and the ring interfaces for both properties. Gorensteinness requires local
Noetherianity and Gorenstein local rings, while the Cohen-Macaulay condition is
expressed via affine open neighborhoods with Cohen-Macaulay coordinate rings.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.Gorenstein

end AlgebraicGeometry.Scheme.Gorenstein

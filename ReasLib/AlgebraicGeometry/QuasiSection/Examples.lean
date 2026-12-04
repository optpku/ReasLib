/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AffineLine.FpTAway
public import ReasLib.AlgebraicGeometry.QuasiSection.Morphism
public import ReasLib.AlgebraicGeometry.Scheme.GoldenInteger

/-!
# Affine examples for quasi-sections

This module re-exports quasi-sections defined by splitting after a finite
surjective base change, together with two affine setups. One uses the golden
integer order `ℤ[φ]` and the coordinate `φ + 1` on a localized affine line
over `ℤ`. The other is the principal open defined by inverting
`x(x - t)(tx - 1)` over the affine `t`-line in characteristic `p`.
-/

@[expose] public section

namespace AlgebraicGeometry

namespace GoldenIntegerQuasiSection

end GoldenIntegerQuasiSection

namespace FpTAwayAffineLine

end FpTAwayAffineLine

end AlgebraicGeometry

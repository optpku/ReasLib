/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.ChartCartesian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Quotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.CommRingAdjunction

/-!
# The actual algebra point of the constructed affine spectrum atlas

For every étale test chart of X, pull back the stored base atlas using its
supplied relative representability data. Each comma chart over the spectrum
pullback gives an actual scheme map to this overlap and a map to the spectrum
atlas. Section evaluation yields its ring map; the canonical direct-image
cone lift assembles those maps into the atlas algebra point.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.AlgebraicSpace.QcAlgebraUnder

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace

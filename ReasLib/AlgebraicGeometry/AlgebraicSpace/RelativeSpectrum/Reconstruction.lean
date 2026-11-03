/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.PointQuotient

/-!
# Reconstruct algebra maps by actual atlas-section gluing

A descended point has its concrete atlas pullback and spectrum lift. Pull the
atlas's actual algebra map back along that lift. On each direct-image scheme
chart, its section maps glue over the native pullback of the atlas cover. The
canonical direct-image cone lift then assembles the global algebra map.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {T : Over S}

namespace relativeSpectrumAlgebraMap

end relativeSpectrumAlgebraMap

end AlgebraicGeometry.AlgebraicSpace

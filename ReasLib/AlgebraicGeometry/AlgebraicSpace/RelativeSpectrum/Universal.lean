/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Reconstruction

/-!
# Universal algebra maps and the relative-spectrum hom correspondence

Evaluate each actual scheme-valued spectrum point's reconstructed algebra map
on direct-image comma charts. The canonical chart-cone lift assembles these
values into the universal algebra map. The hom correspondence uses this map
in one direction and the original point constructor in the other. Its inverse
recovers coefficients on affine section spectra of atlas overlaps and glues
them in the supplied algebra sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace.QcAlgebraUnder

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace

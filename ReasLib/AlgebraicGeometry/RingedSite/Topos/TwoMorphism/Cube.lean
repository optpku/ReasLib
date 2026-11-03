/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Square

/-!
# Open cubes of morphisms of ringed topoi

The solid diagram with two commutative squares of ringed topoi, three connecting
morphisms, and invertible `2`-cells on the left and lower faces. The remaining
edge from the upper-right vertex of the back face to the upper-right vertex of
the front face is not part of the data.
-/

@[expose] public section

open CategoryTheory
open RingedSite.ToposHom

noncomputable section

universe uC2 vC2 uC2p vC2p uB2 vB2 uB2p vB2p
  uC1 vC1 uC1p vC1p uB1 vB1 uB1p vB1p w

namespace RingedSite.ToposHom

namespace OpenCube

end OpenCube

end RingedSite.ToposHom

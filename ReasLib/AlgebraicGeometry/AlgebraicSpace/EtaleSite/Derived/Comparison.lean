/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Derived
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Module.Derived

/-!
# Derived comparison of big and small étale direct images of algebraic spaces

Restriction from `(Spaces/Y)_étale` to the small étale sites identifies the
unbounded derived direct images, including after mixed small/big restriction
along a fibre-product square.
-/

@[expose] public section

open CategoryTheory
open RingedSite.Hom
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig
open AlgebraicGeometry.AlgebraicSpace.Etale.Derived
open AlgebraicGeometry.AlgebraicSpace.Etale.Module.Derived

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Etale.Derived

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Etale.Derived

namespace AlgebraicGeometry.AlgebraicSpace.Etale.Module.Derived

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Etale.Module.Derived

end

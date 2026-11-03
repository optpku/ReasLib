/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.ProperSupport
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.SpacePoint

/-!
# Space-level Quot points of a quasi-coherent module

This module extends the scheme-level Quot-points of `Quot_{F/X/B}` to an
algebraic space `T` over `S`, via a morphism `h : T ⟶ B` and a
kernel-identified finitely presented `T`-flat quotient of the pullback of `F`
to `X ×_{B,h} T` whose support is proper over `T`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Quot

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

namespace QuotSpacePoint

end QuotSpacePoint

namespace QuotSpaceQuotient

end QuotSpaceQuotient

end AlgebraicGeometry.AlgebraicSpace.Quot

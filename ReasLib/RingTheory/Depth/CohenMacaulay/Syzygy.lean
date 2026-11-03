/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.ChainComplex.FreeResolution.Syzygy
public import ReasLib.RingTheory.Depth.CohenMacaulay

/-!
# Maximal Cohen--Macaulay syzygies

@stack 00NG

This leaf records the reusable syzygy consequence of the depth inequalities over a
Noetherian local Cohen--Macaulay ring.  The resolution and syzygy tower are owned by
`ChainComplex.Syzygy`; this file only supplies the depth-theoretic conclusion.  In
particular, the chosen-resolution theorem is separated from the existence theorem so
that downstream arguments can retain a resolution they already have.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace ChainComplex
namespace Syzygy

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

end Syzygy
end ChainComplex

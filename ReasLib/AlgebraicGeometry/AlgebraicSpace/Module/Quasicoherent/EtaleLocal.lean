/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.AlgebraicGeometry.AffineScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points

/-!
# Étale-local characterizations of quasi-coherence

Quasi-coherence of an `𝒪_X`-module on an algebraic space is tested after pullback
along étale morphisms from algebraic spaces, from schemes, and from affine schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

namespace IsQuasicoherent

namespace existsEtale

end existsEtale

namespace existsScheme

end existsScheme

namespace forallAffine

end forallAffine

end IsQuasicoherent

namespace IsQuasicoherent

end IsQuasicoherent

end AlgebraicGeometry.AlgebraicSpace.Modules

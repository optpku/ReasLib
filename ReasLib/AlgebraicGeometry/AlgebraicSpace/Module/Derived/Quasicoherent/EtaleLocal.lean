/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pullback.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective

/-!
# Étale-local characterizations of derived quasi-coherence

Membership of an object of `D(𝒪_X)` in `D_QCoh(𝒪_X)` is tested after étale derived
pullback from affine schemes, from schemes, and from algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace DerivedQCoh

namespace forallAffine

end forallAffine

namespace forallScheme

end forallScheme

namespace existsScheme

end existsScheme

namespace existsEtale

end existsEtale

end DerivedQCoh

end AlgebraicGeometry.AlgebraicSpace

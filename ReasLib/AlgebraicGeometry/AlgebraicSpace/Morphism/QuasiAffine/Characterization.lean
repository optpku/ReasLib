/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.QuasiAffine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Factorization

/-!
# Quasi-affine morphisms via relative spectrum factorization

A qcqs morphism of algebraic spaces is quasi-affine iff the canonical first factor
through the relative spectrum of the pushforward structure sheaf is an open
immersion.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace QuasiAffine

end QuasiAffine

end AlgebraicGeometry.AlgebraicSpace

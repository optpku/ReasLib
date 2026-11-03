/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Algebra.Pushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Algebra.IntegralClosure
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Basic

/-!
# Relative normalization of algebraic spaces

For a quasi-compact quasi-separated morphism, the relative spectrum of the integral closure
of the target structure sheaf in the direct image of the source structure sheaf carries
a canonical factorization of the morphism.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace

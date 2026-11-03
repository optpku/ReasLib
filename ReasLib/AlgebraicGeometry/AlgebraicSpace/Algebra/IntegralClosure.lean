/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Algebra.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Affine

/-!
# Integral closure of the structure sheaf in a quasi-coherent algebra

On the small étale site of an algebraic space, the integral closure of `𝒪_X` in a
quasi-coherent `𝒪_X`-algebra `A` is the sheaf whose sections over `U` are the elements of
`A(U)` that become integral after restriction along some covering family.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace.QcAlgebraUnder

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.QcAlgebraUnder

end AlgebraicGeometry.AlgebraicSpace.QcAlgebraUnder

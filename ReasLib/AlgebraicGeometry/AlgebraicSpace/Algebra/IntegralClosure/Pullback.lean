/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Algebra.IntegralClosure
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Algebra.Pullback

/-!
# Smooth pullback of integral closures of quasi-coherent algebras

For a smooth morphism of algebraic spaces, formation of the integral closure of the
structure sheaf in a quasi-coherent algebra commutes with pullback.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.QcAlgebraUnder

end AlgebraicGeometry.AlgebraicSpace.QcAlgebraUnder

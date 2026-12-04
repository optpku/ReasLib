/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.ProperSupport
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.FinitePresentation

/-!
# Finitely presented quotients and quotients with proper support

This module reexports the functor of finitely presented quasi-coherent quotients and
the Grothendieck Quot functor for algebraic spaces. Both identify quotients by their
kernels. The Grothendieck Quot functor also requires flatness over the test scheme
and support proper over that scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Quot

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

namespace QuotPoint

end QuotPoint

end AlgebraicGeometry.AlgebraicSpace.Quot

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Algebra.Chart
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Logic.Function.Basic

/-!
# Actual quasi-coherent algebra base change on affine étale charts

The canonical commutative-ring pushout records the scalar extension of the
algebra's actual section map. Quasi-coherence identifies this pushout with the
sections on an affine source chart. The inverse function searches the fibers
of that fixed map; its data do not take a bijectivity proof as an input.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.QcAlgebraUnder

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.QcAlgebraUnder

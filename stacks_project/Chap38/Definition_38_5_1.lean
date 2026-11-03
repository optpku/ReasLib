/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.CompleteDevissageOver
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Definition 38.5.1: a complete dévissage of `F / X / S` over `s` is a finite nonempty
sequence of one-step dévissages whose comparison maps are isomorphisms at the unique generic
points of the fibres and whose final comparison has zero cokernel. -/


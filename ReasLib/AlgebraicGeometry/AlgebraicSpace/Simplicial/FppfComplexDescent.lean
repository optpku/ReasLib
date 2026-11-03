/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.DerivedCocycle
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.FppfHypercovering

/-!
# Fppf descent of quasi-coherent complexes

Quasi-coherent derived objects with a coface cocycle descend along an fppf
hypercovering when their last-vertex pullbacks have no negative self-extensions.
-/

@[expose] public section

universe u

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open Opposite Functor
open scoped Simplicial

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.Simplicial

end

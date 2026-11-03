/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.WeaklyAssociatedPoints
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak.ExactSequence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Weakly associated points in exact sequences

This module relates the weakly associated points of the terms in a short exact complex of
quasi-coherent modules on an algebraic space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X : AlgebraicSpace S} 

end AlgebraicGeometry.AlgebraicSpace.Modules

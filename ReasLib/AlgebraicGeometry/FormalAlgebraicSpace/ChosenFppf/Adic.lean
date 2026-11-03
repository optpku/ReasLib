/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CommSq
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.AdicTypes
public import ReasLib.RingTheory.Topology.Adic.Hom
public import ReasLib.Topology.Algebra.Ring.Taut
import Mathlib.Tactic.CrossRefAttribute

/-!
# Adic morphisms of locally adic* formal algebraic spaces

A morphism of locally adic* formal algebraic spaces is adic when it is
representable by algebraic spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite TopologicalRing

noncomputable section

universe u v

namespace AlgebraicGeometry

namespace Adic

end Adic

end AlgebraicGeometry

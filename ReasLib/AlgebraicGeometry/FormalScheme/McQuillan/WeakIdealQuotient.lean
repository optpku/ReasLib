/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.AlgebraicGeometry.FormalScheme.McQuillan
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Thickening
public import ReasLib.AlgebraicGeometry.FormalScheme.McQuillan.Ideal
public import ReasLib.AlgebraicGeometry.FormalScheme.McQuillan.ChosenFppf.Points

/-!
# Quotient schemes of weak ideals of definition

A weak ideal of definition `I` on a McQuillan formal scheme `X` determines the
scheme `Z = (X, O_X / I)` on the same underlying space, together with the
obvious morphism `ofScheme.obj Z ⟶ X` whose kernel recovers `I`.
-/

@[expose] public section

universe u v

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open AlgebraicGeometry AlgebraicGeometry.ChosenBigFppfSite TopologicalRing

namespace AlgebraicGeometry.McQuillan.FormalScheme

end AlgebraicGeometry.McQuillan.FormalScheme

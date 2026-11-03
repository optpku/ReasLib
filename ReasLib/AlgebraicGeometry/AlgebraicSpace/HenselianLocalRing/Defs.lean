/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.RingTheory.Henselian
public import ReasLib.Algebra.Category.CommRingCat.ULift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent

/-!
# Henselian local rings of decent algebraic spaces

The henselian local ring of a decent algebraic space `X` at a point `x ∈ |X|` is the
colimit of the global-section rings `Γ(U, 𝒪_U)` indexed by elementary étale
neighbourhoods `(U, u) ⟶ (X, x)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Elementary

end AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Elementary

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace

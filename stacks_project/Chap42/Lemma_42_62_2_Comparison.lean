/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap42.Lemma_42_62_1_IntersectionProduct
public import stacks_project.Chap42.Lemma_42_62_5_IntersectionProduct
public import stacks_project.Chap42.Proposition_42_60_2
public import stacks_project.Chap42.«42_37_1_1_FundamentalCycle»
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

public import ReasLib.AlgebraicGeometry.BivariantClass.Fundamental

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.BivariantClass

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup

end AlgebraicGeometry.ChowGroup

/- Fundamental-class duality for smooth schemes of constant dimension over a field. -/

/- Fundamental-class cap converts composition to the smooth diagonal intersection product. -/


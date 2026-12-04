/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Relative.Cycle
public import ReasLib.AlgebraicGeometry.BivariantClass.Group
public import ReasLib.AlgebraicGeometry.ChowGroup.Intersection.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Proper.Over

/-!
# Fundamental cycles in bivariant intersection theory

This module collects the relative Chow group interface for fundamental and
associated cycles, the additive framework for bivariant classes, and the
intersection-theory interface for smooth schemes. It also re-exports
properness results for morphisms in the category of schemes over a base.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

section DimensionedBase

variable {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]

end DimensionedBase

section OverField

variable {k : Type u} [Field k]

end OverField

end AlgebraicGeometry.BivariantClass

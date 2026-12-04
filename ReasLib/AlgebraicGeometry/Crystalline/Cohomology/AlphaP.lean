/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Functoriality.Coefficients
public import ReasLib.AlgebraicGeometry.Crystalline.Cohomology.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.AlphaP
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Crystal
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Crystalline cohomology and iterated αₚ-covers

This module brings together crystalline cohomology pullback, crystalline coefficients
and iterated `α_p`-covers in characteristic `p`. Locally on the target, these covers
are finite composites of maps that adjoin a `p`-th root of a function. The imports
also supply derived-category homology sequences.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Pretriangulated
open SheafOfModules

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Crystalline

variable {p : ℕ} [Fact p.Prime] (B : Base.{u} p)
variable (h_p_mem : ∀ V : B.scheme.affineOpens, (p : Γ(B.scheme, V)) ∈ B.ideal.ideal V)
variable {X' : Scheme.{u}} (f : X' ⟶ B.source) (x'₀ : X' ⟶ B.ideal.subscheme)
variable (h_over : f ≫ B.sourceToClosed = x'₀)
variable [Scheme.IsCharP B.source p] [Scheme.IsCharP X' p]
variable [IsIteratedAlphaPCover p f]


variable [HasDerivedCategory.{u + 1} (Sheaf B.source.smallZariskiTopology AddCommGrpCat.{u + 1})]
variable [HasDerivedCategory.{u + 1} (Sheaf X'.smallZariskiTopology AddCommGrpCat.{u + 1})]



end AlgebraicGeometry.Scheme.Crystalline

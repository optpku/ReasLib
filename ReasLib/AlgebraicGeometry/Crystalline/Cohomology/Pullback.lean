/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Cohomology.Abelian
public import ReasLib.AlgebraicGeometry.Crystalline.Functoriality.Coefficients
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.DerivedSections

/-!
# Pullback infrastructure for crystalline cohomology

This module reexports the crystalline functoriality interfaces for abelian
sheaves and module coefficients. It also exports the derived sections
interface on the small Zariski site, the setting for comparing cohomology
along a morphism of schemes over a fixed divided-power base.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SheafOfModules

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Crystalline

variable {p : ℕ} [Fact p.Prime] (B : Base.{u} p)
variable {X' : Scheme.{u}} (f : X' ⟶ B.source) (x'₀ : X' ⟶ B.ideal.subscheme)
variable (h_over : f ≫ B.sourceToClosed = x'₀)
variable (h_p' : ∀ U : X'.affineOpens, IsNilpotent (p : Γ(X', U)))


variable [HasDerivedCategory.{u + 1} (Sheaf B.source.smallZariskiTopology AddCommGrpCat.{u + 1})]
variable [HasDerivedCategory.{u + 1} (Sheaf X'.smallZariskiTopology AddCommGrpCat.{u + 1})]



end AlgebraicGeometry.Scheme.Crystalline

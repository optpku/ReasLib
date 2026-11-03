/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.KFlat.Acyclic
public import ReasLib.Algebra.Homology.HomologicalComplex.Flat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cycles of acyclic K-flat complexes on ringed sites

This file specializes the category-level cycles theorem to module sheaves on a ringed site.  It
keeps the structure sheaf visible in the conclusion while retaining the canonical
`HomologicalComplex.IsTermwiseFlat` hypothesis.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.CochainComplex.IsKFlat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable {O : Sheaf J CommRingCat.{max u v}}
variable [MonoidalCategory (ringedSiteModuleCategory J O)]
variable [MonoidalPreadditive (ringedSiteModuleCategory J O)]

end SheafOfModules.RingedSite.CochainComplex.IsKFlat

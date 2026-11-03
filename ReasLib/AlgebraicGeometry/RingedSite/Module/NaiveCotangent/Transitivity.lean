/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.Transitivity
public import ReasLib.Algebra.Homology.CochainComplex.MappingCone.SixTerm
import Mathlib.Tactic.CrossRefAttribute

/-!
# Transitivity for naive cotangent complexes

A tower of commutative ring sheaves has three canonical naive cotangent complexes.  This file
packages the comparison with the mapping cocone at the level of an arbitrary ringed site; the
opens-site and ringed-space statements are specializations of this owner.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe u

namespace SheafOfModules.RingedSite.NaiveCotangent

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {O₁ O₂ O₃ : Sheaf J CommRingCat.{u}}

namespace Transitivity

end Transitivity

end SheafOfModules.RingedSite.NaiveCotangent

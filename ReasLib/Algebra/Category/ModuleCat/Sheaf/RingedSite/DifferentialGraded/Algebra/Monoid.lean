/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Algebra
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Component
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Complex.Monoidal
public import ReasLib.CategoryTheory.GradedObject.Monoid
import Mathlib.Tactic.CrossRefAttribute

/-!
# Differential graded algebra sheaves as monoid objects

A differential graded algebra is canonically a monoid object in the monoidal category of cochain
complexes.  This file assembles the unit and multiplication from their homogeneous components and
packages the construction functorially.  Relative tensor products can consequently use Mathlib's
generic bimodule API instead of a parallel sheaf-specific tensor-product interface.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ComplexShape
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.DifferentialGradedAlgebra

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max u v, w}]
variable {𝒪 : Sheaf J CommRingCat.{w}}

end

end SheafOfModules.RingedSite.DifferentialGradedAlgebra

end

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Algebra.Monoid
public import ReasLib.CategoryTheory.Functor.Equivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Differential graded algebras as monoid objects

Differential graded algebras over a commutative ring sheaf are equivalent to monoid objects in the
monoidal category of cochain complexes of modules.  The inverse construction extracts the unit and
every homogeneous multiplication map from the corresponding morphisms of total complexes.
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

-- Local declaration justification (parser conflict): these aliases only abbreviate the canonical
-- ambient module and cochain-complex categories; they install no data, instance, or public syntax.
local notation "ModO" => moduleCategory (J := J) (𝒪 := 𝒪)
local notation "CpxO" => CochainComplex ModO ℤ

end

end SheafOfModules.RingedSite.DifferentialGradedAlgebra

end

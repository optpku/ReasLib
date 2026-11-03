/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Algebra.Monoid
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Underlying graded monoids of differential graded algebra sheaves

Forgetting the differential of a differential graded algebra retains a monoid object in the
monoidal category of integer-graded module sheaves.  This is the algebra owner used by relative
graded tensor products and graded flatness.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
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

-- Local declaration justification (parser conflict): these lexical aliases shorten the ambient
-- module and graded categories without competing with the public `DGA(𝒪)` notation scope.
local notation "ModO" => moduleCategory (J := J) (𝒪 := 𝒪)
local notation "GrdO" => GradedObject ℤ ModO

end

end SheafOfModules.RingedSite.DifferentialGradedAlgebra

end

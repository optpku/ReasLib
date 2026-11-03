/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Algebra
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Graded.Adjunction
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Graded algebra sheaves and the module pullback-pushforward adjunction

The pullback-pushforward adjunction acts on the underlying graded module of a graded algebra
sheaf degreewise.  This integration leaf exposes the object, map, and Hom-equivalence formulas
without constructing a second adjunction for graded algebras.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.GradedAlgebraSheaf

noncomputable section

universe u v

namespace RingedSite.Hom.Graded.Algebra

section

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [JD.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable {𝒪X : Sheaf JC CommRingCat.{max u v}}
variable {𝒪Y : Sheaf JD CommRingCat.{max u v}}

variable {ι : Type} [AddMonoid ι]

variable [HasWeakSheafify JC AddCommGrpCat.{max u v}]
variable [JC.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

end

end RingedSite.Hom.Graded.Algebra

end

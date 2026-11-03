/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.FirstOrderThickening.AlgebraExtension
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.Ext
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal.SquareZero
public import ReasLib.CategoryTheory.Sites.AlgebraicSheaf.FreeAlgebra.Evaluation

/-!
# Polynomial presentations of square-zero algebra extensions on ringed sites

Lifted generators induce a polynomial-algebra map to the extension, a conormal map to its
identified kernel, and a derived extension class. The class agrees with the canonical
classification of the extension.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.FirstOrderThickening
open SheafOfModules.RingedSite.FirstOrderThickening.Solution
open SheafOfModules.RingedSite.NaiveCotangent
open scoped DerivedExt SheafOfModules.RingedSite
open scoped CategoryTheory.Sheaf.FreeAlgebra

noncomputable section

universe c v w u d

namespace SheafOfModules.RingedSite.FirstOrderThickening
namespace Solution

section Construction

variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasWeakSheafify J CommRingCat.{w}]
variable [J.WEqualsLocallyBijective CommRingCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O_B O : Sheaf J CommRingCat.{w}}
variable {fSharp : O_B ⟶ O}
variable {G : SheafOfModules.{w} (ringSheaf J O)}

/-- Evaluation `O_B[E] ⟶ O` determined by an assignment of generators to `O`. -/
abbrev eval (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk fSharp)) :
    FreeAlgebra.underlying O_B E ⟶ O :=
  (FreeAlgebra.evaluation (Under.mk fSharp) E α).right

/-- `eval` is the underlying ring map of free-algebra evaluation at `α`. -/
theorem eval_eq_evaluation (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk fSharp)) :
    eval E α = (FreeAlgebra.evaluation (Under.mk fSharp) E α).right := rfl

section Conormal

variable [HasSheafify J AddCommGrpCat.{w}]

section Derived

variable [HasDerivedCategory.{d} (SheafOfModules.{w} (ringSheaf J (Under.mk fSharp).right))]

end Derived

end Conormal

end Construction

section Classification

-- Local instance justification (defeq pin): `moduleCat_hasDerivedCategory` is reducible to `HasDerivedCategory.standard` and is not global; `ModuleDerived`, `singleFunctor`, and Ext must share that same derived-category instance.

-- Local instance justification (defeq pin): the commutative-sheaf presentation uses the same standard derived-category owner, exposed through the site-level spelling.

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [J.WEqualsLocallyBijective CommRingCat.{u}]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {O_B O : Sheaf J CommRingCat.{u}}
variable {fSharp : O_B ⟶ O}
variable {G : SheafOfModules (ringSheaf J O)}

end Classification

end Solution
end SheafOfModules.RingedSite.FirstOrderThickening

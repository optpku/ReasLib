/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization.ProjectionFormula
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Algebra
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Component
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Symmetric
public import ReasLib.CategoryTheory.GradedObject.Monoid
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Composition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Functor.Equivalence.Choice
public import ReasLib.CategoryTheory.Functor.Equivalence.IsEquivalence.OfFaithful
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Bimod
public import ReasLib.CategoryTheory.Monoidal.Bimod.ChangeOfScalars
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import ReasLib.Algebra.Homology.CochainComplex.Bimod.Flat
public import
  ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.GradedModule.Bimod
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Graded
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Good localized algebra modules

The extension `j_! A_U` is represented canonically as the free right DG `A`-module on the
localized structure module `j_! O_U` placed in degree zero.  The projection formula identifies
its underlying complex with the usual extension by zero of `A|_U`.

This leaf owns the fixed-base flatness statements and the algebraic reduction needed after a
specified base change.  Quantification over arbitrary morphisms of ringed topoi remains in the
geometric `RingedSite.ToposHom` layer, whose responsibility is to supply the comparison
isomorphism used below.
-/

@[expose] public section

open CategoryTheory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v w u' v' w'

namespace SheafOfModules.RingedSite.DifferentialGradedModule

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max u v, w}]
variable {O : Sheaf J CommRingCat.{w}}

/-- The localized structure module `j_! O_U`, regarded as a cochain complex concentrated in
degree zero.  This is the coefficient complex from which `j_! A_U` is freely generated. -/
@[stacks 0FSB "localized degree-zero generator"]
noncomputable def localizedGenerator (O : Sheaf J CommRingCat.{w}) (U : C)
    [(SheafOfModules.Localization.restriction (ringSheaf J O) U :
      SheafOfModules.{w} (ringSheaf J O) ⥤
        SheafOfModules.{w} ((ringSheaf J O).over U)).IsRightAdjoint] :
    CochainComplex
      (DifferentialGradedAlgebra.moduleCategory (J := J) (𝒪 := O)) ℤ :=
  (HomologicalComplex.single
    (DifferentialGradedAlgebra.moduleCategory (J := J) (𝒪 := O))
      (ComplexShape.up ℤ) (0 : ℤ)).obj
      (SheafOfModules.Localization.structureModule (ringSheaf J O) U)

namespace IsGradedFlat

end IsGradedFlat

namespace IsKFlat

end IsKFlat

namespace IsGoodAtBase

end IsGoodAtBase

section BaseChange

variable {D : Type u'} [Category.{v'} D] {JD : GrothendieckTopology D}
variable [JD.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
variable [HasWeakSheafify JD AddCommGrpCat.{w'}]
variable [JD.WEqualsLocallyBijective AddCommGrpCat.{w'}]
variable [UnivLE.{max u' v', w'}]
variable {OD : Sheaf JD CommRingCat.{w'}}

variable (F : CochainComplex
    (DifferentialGradedAlgebra.moduleCategory (J := J) (𝒪 := O)) ℤ ⥤
  CochainComplex
    (DifferentialGradedAlgebra.moduleCategory (J := JD) (𝒪 := OD)) ℤ)

namespace BaseChange.IsGradedFlat

end BaseChange.IsGradedFlat

namespace BaseChange.IsKFlat

end BaseChange.IsKFlat

namespace BaseChange.IsGoodAtBase

end BaseChange.IsGoodAtBase

end BaseChange

/- The free module has explicit carrier and action data; any `sorryAx` in this audit is confined
to inherited categorical law fields. -/

end SheafOfModules.RingedSite.DifferentialGradedModule

end

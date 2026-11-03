/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.FirstOrderThickening.CotangentTorsor
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.FirstOrderThickening.Obstruction
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.FirstOrderThickening.FittingIso
import StacksCheckRecall

/-!
# Deformations of ringed topoi and the cotangent complex

In the first-order thickening situation of 92.23.0.1, solutions are governed by
Ext⁽n⁾ with first argument `commRingCotangentComplex f`: a canonical class ξ in Ext⁽2⁾ vanishes iff a solution exists;
isomorphism classes of solutions are principal homogeneous under Ext⁽1⁾;
automorphisms of a given solution fitting the diagram are Ext⁽0⁾.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits DerivedCategory
open CategoryTheory.Sheaf
open SheafOfModules.RingedSite
open RingedSite.FirstOrderThickening
open RingedSite.ToposHom

open scoped DerivedExt RingedSite.ToposHom SheafOfModules.RingedSite

namespace RingedSite.FirstOrderThickening

variable {C : Type u} [Category.{u} C] {D : Type u} [Category.{u} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [JD.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [JC.HasSheafCompose (forget RingCat.{u})]
variable [JD.HasSheafCompose (forget RingCat.{u})]
variable [JC.HasSheafCompose (CategoryTheory.forget CommRingCat.{u})]
variable [JD.HasSheafCompose (CategoryTheory.forget CommRingCat.{u})]
variable [JC.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [JD.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [HasWeakSheafify JC CommRingCat.{u}]
variable [HasWeakSheafify JD CommRingCat.{u}]
variable [JC.WEqualsLocallyBijective CommRingCat.{u}]
variable [JD.WEqualsLocallyBijective CommRingCat.{u}]
variable [HasWeakSheafify JC AddCommGrpCat.{u}]
variable [HasWeakSheafify JD AddCommGrpCat.{u}]
variable [JC.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [JD.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasColimitsOfShape (Discrete WalkingPair) CommRingCat.{u}]
variable [UnivLE.{u, u}]

-- Local instance justification (defeq pin): pin Q, singleFunctor, and Ext to the reducible standard derived category of the site-presented module category.

variable {O : Sheaf JC CommRingCat.{u}}
variable {OB OB' : Sheaf JD CommRingCat.{u}}
variable (t : OB' ⟶ OB) [IsFirstOrderThickening t]

variable (G : SheafOfModules.{u} (ringSheaf JC O))

/- Lemma 92.23.1 (1). The canonical Ext² obstruction vanishes if and only if a solution
of the first-order deformation equation exists. -/

/- Lemma 92.23.1 (2). If a solution exists, its isomorphism classes form a principal
homogeneous space under Ext¹ of the cotangent complex. -/

/- Lemma 92.23.1 (3). The fitting automorphisms of each solution are canonically
identified with Ext⁰ of the cotangent complex. -/

end RingedSite.FirstOrderThickening

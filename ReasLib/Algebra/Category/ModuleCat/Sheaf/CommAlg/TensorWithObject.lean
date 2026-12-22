/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.Category.Ring.Limits
public import ReasLib.Algebra.Category.DifferentialGraded.Functor
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CommAlg.DifferentialGraded
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction.Complex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.Algebra.Category.ModuleCat.Transport
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Composition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Functor.Equivalence.Choice
public import ReasLib.CategoryTheory.Functor.Equivalence.IsEquivalence.OfFaithful
public import ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct

/-!
# Tensoring with a complex over a commutative algebra sheaf

This is the coefficient-linear owner of the sectionwise construction used by Lemma 22.35.1.
The coefficient ring `R` is kept explicit, while the cohomological grading remains `ℤ`.
The older integral ringed-site API is intentionally independent of this file.
-/

@[expose] public section

noncomputable section

universe r u v w z t

open CategoryTheory CategoryTheory.Limits
open CochainComplex.HomComplex
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open SheafOfModules.RingedSite.ModuleSheafification
open scoped SheafOfModules.CommAlg

namespace SheafOfModules.CommAlg.TensorWithObject

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ (CommAlgCat.{w} R) CommRingCat.{w})]
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O : Sheaf J (CommAlgCat.{w} R)}

/-- Degree-`n` sections of `K`, restricted along the base-ring map to an `R`-module. -/
@[stacks 09LV "degreewise sections as restricted scalar modules"]
abbrev Section (K : Complex.{r, u, v, w, max u z} O) (U : Cᵒᵖ) (n : ℤ) :
    ModuleCat.{max u z} R :=
  (ModuleCat.restrictScalars (SheafOfModules.CommAlg.baseRingHom O U)).obj
    ((K.X n).val.obj U)

/-- Multiplication by a local structure-ring section on a homogeneous section module. -/
@[stacks 09LV "local scalar action on homogeneous sections"]
def scalarValue (K : Complex.{r, u, v, w, max u z} O) (U : Cᵒᵖ) (n : ℤ)
    (rU : (CategoryTheory.Sheaf.CommAlg.ring O).obj.obj U)
    (x : Section K U n) : Section K U n :=
  rU • (x : ((K.X n).val.obj U))

section Sheafification

variable [HasWeakSheafify J AddCommGrpCat.{max u z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u z}]

end Sheafification

section Sheafification

variable [HasWeakSheafify J AddCommGrpCat.{max u z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u z}]

end Sheafification

end SheafOfModules.CommAlg.TensorWithObject

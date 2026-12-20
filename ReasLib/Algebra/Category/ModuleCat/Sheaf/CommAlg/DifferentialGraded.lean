/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded.Endomorphism
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CommAlg.Linear
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded

/-!
# Differential graded module sheaves over an algebra sheaf

This file owns the coefficient-linear complex category and its endomorphism DGA.  Constructions
such as enriched Hom and tensoring with a fixed complex can therefore share one low-level owner.
-/

@[expose] public section

noncomputable section

universe r u v w z

open CategoryTheory
open scoped SheafOfModules.CommAlg

namespace SheafOfModules.CommAlg

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ (CommAlgCat.{w} R) CommRingCat.{w})]
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O : Sheaf J (CommAlgCat.{w} R)}

/-- Cochain complexes of module sheaves over a sheaf of commutative `R`-algebras.

This is a named type owner, rather than an `abbrev`, so the algebra sheaf and its coefficient
ring remain visible to typeclass search. -/
@[stacks 09LV "complexes of modules over an algebra sheaf"]
def Complex (O : Sheaf J (CommAlgCat.{w} R)) :=
  CochainComplex (SheafOfModules.CommAlg.Modules.{r, u, v, w, z} O) ℤ

/-- The ordinary category of complexes of module sheaves over `O`. -/
@[stacks 09LV "category of complexes over an algebra sheaf"]
noncomputable instance category (O : Sheaf J (CommAlgCat.{w} R)) : Category (Complex O) :=
  inferInstanceAs
    (Category (CochainComplex (SheafOfModules.CommAlg.Modules.{r, u, v, w, z} O) ℤ))

/-- The canonical integer shifts on complexes of module sheaves over `O`. -/
@[stacks 09LV "shifts of complexes over an algebra sheaf"]
noncomputable instance complexHasShift (O : Sheaf J (CommAlgCat.{w} R)) :
    HasShift (Complex O) ℤ :=
  inferInstanceAs
    (HasShift
      (CochainComplex (SheafOfModules.CommAlg.Modules.{r, u, v, w, z} O) ℤ) ℤ)

#guard_msgs(drop info) in
#synth Category (Complex O)
#guard_msgs(drop info) in
#synth HasShift (Complex O) ℤ

end SheafOfModules.CommAlg

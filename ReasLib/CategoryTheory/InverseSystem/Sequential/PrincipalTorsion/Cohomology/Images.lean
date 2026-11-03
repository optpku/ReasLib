/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FiniteLength
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology
public import ReasLib.CategoryTheory.InverseSystem.Sequential.PrincipalTorsion.Cohomology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stage-one images in principal torsion cohomology towers

The image and intersection objects used in the finite-length refinement are independent of a
particular textbook proof.  They are exposed here as submodules so later arguments can use the
same objects without rebuilding linear transition maps.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace CategoryTheory.SequentialInverseSystem.PrincipalTorsion.Cohomology

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable {A : Type w} [CommRing A]
variable [HasWeakSheafify J (ModuleCat.{max u v w} A)]
variable [HasSheafify J AddCommGrpCat.{max u v w}]
variable [HasExt (Sheaf J AddCommGrpCat.{max u v w})]
variable [J.HasSheafCompose
  (forget₂ (ModuleCat.{max u v w} A) AddCommGrpCat.{max u v w})]

end CategoryTheory.SequentialInverseSystem.PrincipalTorsion.Cohomology

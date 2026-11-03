/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Power
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.CategoryTheory.Abelian.GrothendieckAxioms.Sequential
public import ReasLib.CategoryTheory.InverseSystem.Sequential.PrincipalTorsion.Quotient.Kernel
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.SequentialInverseSystem
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

/- Lemma 20.36.1 (0H39) is organized around four conditions on a one-based tower.
The reusable owners are the four presentation predicates in
`SequentialInverseSystem.PrincipalTorsion`; the declarations below retain only the source-facing
condition names and labeled equivalence bridges. -/

/- Lemma 20.36.1 (0H39), source-facing scalar glue is owned by `GlobalSections.Power`. -/

#check @CategoryTheory.SequentialInverseSystem.PrincipalTorsion.Presentation
#check @CategoryTheory.SequentialInverseSystem.PrincipalTorsion.PowerPresentation

#check @CategoryTheory.SequentialInverseSystem.PrincipalTorsion.IsPresented
#check @CategoryTheory.SequentialInverseSystem.PrincipalTorsion.IsPowerPresented

end AlgebraicGeometry.RingedSpace

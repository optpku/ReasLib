/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ClosedSubset.SectionsWithSupport
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
import StacksCheckRecall

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry SheafOfModules.ClosedSubset

noncomputable section

universe u

namespace AlgebraicGeometry

open SheafOfModules.ClosedSubset.SectionsWithSupport

variable {X : RingedSpace.{u}} (Z : Closeds X)
variable (G : SheafOfModules.ClosedSubset.Modules X.ringCatSheaf Z) (F : X.Modules)

/- Lemma 17.13.6 (0G6P): closed-subset pushforward is left adjoint to the functor of sections
supported on the closed subset. -/

/- Lemma 17.13.6: the source Hom-set bijection is the Hom equivalence of the canonical
adjunction. -/

end AlgebraicGeometry

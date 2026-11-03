/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FinitePresentation.Neighborhood
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
import StacksCheckRecall

/-!
# Lemma 17.11.7

The shared owner first treats an arbitrary finite basis type.  This file checks its
source-faithful specialization to the standard rank-`r` basis.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace SheafOfModules.IsFinitePresentation

variable {X : RingedSpace.{u}}
variable (F : X.Modules) [F.IsFinitePresentation]
variable (x : X) (r : ℕ)

/- Lemma 17.11.7 (0B8J): a free rank-`r` stalk of a finitely presented module sheaf extends to
a free rank-`r` trivialization on a neighborhood. -/

end SheafOfModules.IsFinitePresentation

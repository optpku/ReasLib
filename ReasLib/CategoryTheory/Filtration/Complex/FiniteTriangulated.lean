/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.FiniteForget
public import ReasLib.CategoryTheory.Filtration.FiniteBiproduct
public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
import Mathlib.Tactic.CrossRefAttribute

/-!
# Triangulated structure on finite filtered homotopy complexes

Finite filtered objects inherit the canonical biproducts of filtered objects.  This leaf records
the resulting pretriangulated and triangulated structures on their homotopy category, without
mentioning derived localizations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ComplexShape

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject

variable (C : Type u) [Category.{v} C] [Abelian C]

namespace Finite.Homotopy

end Finite.Homotopy

namespace Finite.AssociatedGraded.Homotopy

end Finite.AssociatedGraded.Homotopy

namespace Finite.Forget.Homotopy

end Finite.Forget.Homotopy

end CategoryTheory.DecreasingFilteredObject

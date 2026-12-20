/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Differentials
public import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Transitivity for relative differentials on ringed spaces

For composable morphisms X ⟶ Y ⟶ S, the canonical comparison morphisms form the right-exact
transitivity sequence

  f^* Ω[Y/S] ⟶ Ω[X/S] ⟶ Ω[X/Y] ⟶ 0.

The maps and short complex are explicit data; exactness and epimorphy are exposed separately.
-/

@[expose] public section

open CategoryTheory Limits TopCat TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.Differentials.Transitivity

variable {X Y S : RingedSpace.{u}}

/-- A morphism is the right transitivity morphism when it sends every universal S-relative
differential to the corresponding Y-relative differential. -/
def IsProjection (f : X ⟶ Y) (g : Y ⟶ S)
    (tau : Ω[f ≫ g] ⟶ Ω[f]) : Prop :=
  ∀ {U : (Opens X)ᵒᵖ} (t : X.presheaf.obj U),
    tau.val.app U ((d[f ≫ g]).d t) = (d[f]).d t

end AlgebraicGeometry.RingedSpace.Hom.Differentials.Transitivity

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Skyscraper
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Zero
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.List.TFAE

/-!
# Torsion of local sections

This file relates pointwise torsion of the germs of a section on an integral scheme to
vanishing in the generic stalk and in the associated generic-point skyscraper sheaf.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open scoped AlgebraicGeometry ZeroObject

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.SectionTorsion

variable {X : Scheme.{u}} [hX : IsIntegral X]

/-- The canonical generic point, regarded as a point of a nonempty open subset. -/
def genericPointInOpen {U : X.Opens} (hU : Set.Nonempty (U : Set X)) : U :=
  ⟨genericPoint X,
    ((genericPoint_spec X).mem_open_set_iff U.2).2 (by
      simpa [Set.inter_univ] using hU)⟩

/-- The pushforward to an integral scheme of a module pulled back to its generic point. -/
def genericSkyscraper (ℱ : X.Modules) : X.Modules :=
  (RingedSpace.Module.Skyscraper.functor (genericPoint X)).obj
    ((RingedSpace.Module.pointPullbackFunctor (genericPoint X)).obj ℱ)

/-- The image of a section under the adjunction unit into the generic-point skyscraper module. -/
def genericSkyscraperImage (ℱ : X.Modules) {U : X.Opens} (s : ℱ.val.obj (op U)) :
    (genericSkyscraper ℱ).val.obj (op U) :=
  (((RingedSpace.Module.Skyscraper.adjunction (genericPoint X)).unit.app ℱ).val.app
    (op U)).hom s

end AlgebraicGeometry.Scheme.Modules.SectionTorsion

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [hX : IsIntegral X]

end AlgebraicGeometry.Scheme.Modules

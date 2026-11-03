/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

import ReasLib.AlgebraicGeometry.RingedSpace.Module.Skyscraper
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition

-- Definitions for Lemma 31.11.1 and Definition 31.11.2.

open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace
open Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsIntegral X]

/-- The generic point of an integral scheme belongs to every nonempty open subset. -/
def genericPointInOpen
    (η : X) (hη : IsGenericPoint η (Set.univ : Set X))
    {U : X.Opens} (hU : Set.Nonempty (U : Set X)) : U :=
  ⟨η, (hη.mem_open_set_iff U.2).2 (by simpa [Set.inter_univ] using hU)⟩

end AlgebraicGeometry.Scheme.Modules

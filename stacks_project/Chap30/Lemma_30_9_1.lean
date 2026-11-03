/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsLocallyNoetherian X]
variable (ℱ : X.Modules)

/- Lemma 30.9.1: On a locally Noetherian scheme, coherence of a module is
equivalent to quasi-coherence together with finite type, finite presentation,
and the corresponding finite-module criteria on affine opens and an affine
open cover. The structure module, invertible modules, and finite locally free
modules are coherent. -/

variable (ℒ : X.Modules) 

variable [SheafOfModules.IsFiniteLocallyFree ℱ]

variable (r : ℕ) (𝒢 : X.Modules) [SheafOfModules.IsFiniteLocallyFreeOfRank r 𝒢]

end AlgebraicGeometry.Scheme.Modules

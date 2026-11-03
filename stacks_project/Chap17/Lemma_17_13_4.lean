/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion.Pushforward
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.IsClosedImmersion

variable {X Z : RingedSpace.{u}} {i : Z ⟶ X}

/- Lemma 17.13.4 (1) and (2) are the canonical exactness and fully-faithful API. -/

/- Lemma 17.13.4 (3) (08KS): an `𝒪_X`-module sheaf lies in the essential image of `pushforward i`
exactly when every local section of the ideal sheaf of the closed immersion acts by zero. -/

end AlgebraicGeometry.RingedSpace.IsClosedImmersion

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.CohenMacaulay
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open scoped ENat

universe u

variable {X : Scheme.{u}} [IsLocallyNoetherian X]
variable (ℱ : X.Modules) [ℱ.IsCoherent]

/- Definition 30.11.4: A coherent module on a locally Noetherian scheme is
Cohen-Macaulay if and only if it satisfies `(S_k)` for every `k : ℕ`.
-/

variable {Y : LocallyRingedSpace.{u}}
variable [∀ y : Y, IsNoetherianRing (Y.presheaf.stalk y)]
variable (𝒢 : Y.Modules)

variable (y : Y)

section NonzeroStalk

end NonzeroStalk

variable (x : X) (k : ℕ)

section NonzeroSchemeStalk

end NonzeroSchemeStalk


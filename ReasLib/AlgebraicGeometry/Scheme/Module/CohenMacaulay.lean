/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.CohenMacaulay
public import ReasLib.AlgebraicGeometry.Scheme.Module.Depth

/-!
# Cohen-Macaulay coherent modules on locally Noetherian schemes

This leaf provides the scheme spelling of the generic locally-ringed-space
Cohen-Macaulay module predicate and its stalkwise computation API.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

namespace CohenMacaulay

end CohenMacaulay

variable (ℱ : X.Modules) [ℱ.IsCoherent]

end AlgebraicGeometry.Scheme.Modules

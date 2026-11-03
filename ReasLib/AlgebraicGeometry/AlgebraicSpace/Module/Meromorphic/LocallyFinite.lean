/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.LocallyFinite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Integral
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.Order

/-!
# Local finiteness of prime divisors of a regular meromorphic section

On a locally Noetherian integral algebraic space, the prime divisors at which a
regular meromorphic section of an invertible module fails to lie in `L_ξ`, and
those along which its order is nonzero, form locally finite families in
`Points X`. Here `L_ξ = (Modules.pullback (fromHenselization X ξ)).obj L`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} (X : AlgebraicSpace S)
variable [IsLocallyNoetherian X] 

end AlgebraicGeometry.AlgebraicSpace

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.Length
public import ReasLib.RingTheory.Depth

/-!
# The maximal-ideal primary component of a quotient module

For a submodule `N` of a module `M` over a local ring,
`Submodule.comapMkQPrimaryComponent N` pulls the maximal-ideal primary
component of `M ⧸ N` back along the quotient map. It consists of the
elements of `M` whose classes are annihilated by a power of the maximal ideal.
-/

@[expose] public section

universe u v

open IsLocalRing
open scoped ENat

namespace Submodule

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable (N : Submodule R M)

/-- The inverse image in `M` of the maximal-ideal primary component of `M ⧸ N`. -/
abbrev comapMkQPrimaryComponent : Submodule R M :=
  comap N.mkQ ((maximalIdeal R).primaryComponent (M ⧸ N))

variable [IsNoetherianRing R] [Module.Finite R M]

end Submodule

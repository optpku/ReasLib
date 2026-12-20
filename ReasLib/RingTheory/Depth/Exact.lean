/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.RingTheory.Depth

/-!
# The Depth Lemma

The three symmetric depth inequalities are stated directly for a short exact
sequence of modules.  Finiteness of the middle term is a consequence of short
exactness and is therefore absent from the public parameter list.
-/

@[expose] public section

open CategoryTheory
open scoped ENat

universe u v

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {S : ShortComplex (ModuleCat.{v} R)}
variable [Module.Finite R S.X₁] [Module.Finite R S.X₃]

end CategoryTheory.ShortComplex.ShortExact

namespace Submodule

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- The canonical short complex associated to a submodule quotient. -/
@[stacks 00LX "canonical submodule quotient row"]
abbrev quotientShortComplex {M : Type v} [AddCommGroup M] [Module R M]
    (N : Submodule R M) : ShortComplex (ModuleCat R) :=
  ShortComplex.moduleCatMk N.subtype N.mkQ
    (LinearMap.exact_subtype_mkQ N).linearMap_comp_eq_zero

end Submodule

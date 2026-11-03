/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Topology.Sober
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary
public import ReasLib.Topology.Specialization.Dimension

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A flat morphism is compatible with dimension functions up to the integer shift `c`
when `δ' (g.fiberι s s') = δ s + c` at every generic point `s'` of every fiber over `s`. -/
def IsDimensionFunctionCompatible {S S' : Scheme.{u}}
    [UniversallyCatenary S] [UniversallyCatenary S']
    (g : S' ⟶ S) [Flat g] (δ : S → ℤ) [IsDimensionFunction δ]
    (δ' : S' → ℤ) [IsDimensionFunction δ'] (c : ℤ) : Prop :=
  ∀ (s : S) (s' : g.fiber s), s' ∈ genericPoints (g.fiber s) →
    δ' (g.fiberι s s') = δ s + c

namespace IsDimensionFunctionCompatible

end IsDimensionFunctionCompatible

end AlgebraicGeometry.Scheme.Hom

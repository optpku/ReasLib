/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Topology.Sober
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary
public import ReasLib.Topology.Specialization.Dimension

/-!
# Compatibility of dimension functions under flat morphisms

For a flat morphism `g : S' ⟶ S` between universally catenary schemes,
`IsDimensionFunctionCompatible` compares a dimension function `δ'` on `S'`
with a dimension function `δ` on `S`. At each generic point of the
scheme-theoretic fiber over `s`, the value of `δ'` at its image under the fiber
inclusion must equal `δ s + c`. The same integer shift `c` is used over every
base point and for every generic point of its fiber.
-/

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

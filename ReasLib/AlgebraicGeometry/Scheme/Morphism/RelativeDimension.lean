/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension
public import Mathlib.AlgebraicGeometry.Fiber
public import ReasLib.Topology.KrullDimension.Equidimensional

/-!
# Relative dimensions of scheme morphisms

This leaf packages pointwise upper fibre-dimension bounds and the usual
constant-relative-dimension condition for locally finite-type scheme
morphisms.
-/

@[expose] public section

open TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A morphism has relative dimension at most `d` at `x` when the local
dimension of its fibre at `x` is at most `d`. -/
def RelativeDimensionLEAt {X S : Scheme.{u}}
    (f : X ⟶ S) (d : ℕ) (x : X) : Prop :=
  f.fiberDimensionAt x ≤ (d : WithBot ℕ∞)

/-- A locally finite-type morphism has relative dimension at most `d` when its
fibre dimension is at most `d` at every source point. -/
class RelativeDimensionLE {X S : Scheme.{u}}
    (f : X ⟶ S) (d : ℕ) : Prop extends LocallyOfFiniteType f where
  /-- The fibre-dimension bound at a source point. -/
  relativeDimensionLEAt (x : X) : RelativeDimensionLEAt f d x

/-- A locally finite-type morphism has relative dimension `d` when every
nonempty fibre is equidimensional of topological Krull dimension `d`. -/
class RelativeDimension {X S : Scheme.{u}}
    (f : X ⟶ S) (d : ℕ) : Prop extends LocallyOfFiniteType f where
  /-- Every nonempty fibre is equidimensional. -/
  equidimensionalSpace_fiber (s : S) (h_nonempty : Nonempty (f.fiber s)) :
    EquidimensionalSpace (f.fiber s)
  /-- Every nonempty fibre has the prescribed topological Krull dimension. -/
  topologicalKrullDim_fiber (s : S) (h_nonempty : Nonempty (f.fiber s)) :
    topologicalKrullDim (f.fiber s) = d

end AlgebraicGeometry.Scheme.Hom

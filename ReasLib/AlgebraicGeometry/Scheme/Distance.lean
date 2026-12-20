/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.Connected.Basic
public import ReasLib.Topology.Catenary
public import ReasLib.Topology.IrreducibleCloseds.Soberification.Basic

/-!
# Distance chains on Noetherian schemes

A `Distance.Chain Z y` is a finite zigzag of irreducible point closures from a closed
subset `Z` to a point `y`. The first lower point lies in `Z` and the last upper point
is `y`. Each lower closure is contained in the corresponding upper closure, which also
contains the next lower closure whenever there is one.

`Distance.Chain.ofPoints` constructs a chain from its lower and upper points and the
incidence and endpoint conditions.
-/

@[expose] public section

universe u

open Set TopologicalSpace
open scoped BigOperators

namespace AlgebraicGeometry.Scheme

variable {Y : Scheme.{u}} [IsNoetherian Y]

namespace Distance

/-- A finite zigzag of integral point closures beginning in `Z` and ending at the point `y`. -/
structure Chain (Z : Closeds Y) (y : Y) where
  /-- The number of bridges in the zigzag. -/
  length : ℕ
  /-- The generic points of the lower irreducible closed subsets `Vᵢ`. -/
  lower : Fin (length + 1) → Y
  /-- The generic points of the upper irreducible closed subsets `Wᵢ`. -/
  upper : Fin (length + 1) → Y
  /-- Each `Vᵢ` is contained in `Wᵢ`. -/
  lower_le_upper : ∀ i, lower i ≤ upper i
  /-- Each `Vᵢ₊₁` is contained in `Wᵢ`. -/
  next_lower_le_upper : ∀ i : Fin length, lower i.succ ≤ upper i.castSucc
  /-- The first lower point lies in the prescribed closed subset. -/
  lower_zero_mem : lower 0 ∈ Z
  /-- The final upper point is the endpoint of the zigzag. -/
  upper_last_eq : upper (Fin.last length) = y

namespace Chain

/-- Construct a distance chain from its two point families, incidence relations, and endpoints. -/
def ofPoints {Z : Closeds Y} {y : Y} (length : ℕ)
    (lower upper : Fin (length + 1) → Y)
    (lower_le_upper : ∀ i, lower i ≤ upper i)
    (next_lower_le_upper : ∀ i : Fin length, lower i.succ ≤ upper i.castSucc)
    (lower_zero_mem : lower 0 ∈ Z) (upper_last_eq : upper (Fin.last length) = y) :
    Chain Z y :=
  { length := length
    lower := lower
    upper := upper
    lower_le_upper := lower_le_upper
    next_lower_le_upper := next_lower_le_upper
    lower_zero_mem := lower_zero_mem
    upper_last_eq := upper_last_eq }

end Chain

end Distance

end AlgebraicGeometry.Scheme

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Topology.JacobsonSpace
public import ReasLib.AlgebraicGeometry.PuncturedAffineSpace.AffinePlane
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.AffineCover

/-!
# Finite closed points of the affine plane

This module records the closed `k`-points of `affinePlane k` associated to tuples
`Fin 2 → k`, together with the open complement of a finite family of such points.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedAffinePlane

variable {k : Type u}

/-- The global section of `Spec k` associated to an element of `k`. -/
def specSection [CommRing k] (a : k) : Γ(Spec (CommRingCat.of k), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of k)).inv a

/-- The morphism `Spec k ⟶ affinePlane k` determined by the coordinates `p`. -/
def pointHom [CommRing k] (p : Fin 2 → k) :
    Spec (CommRingCat.of k) ⟶ affinePlane k :=
  AffineSpace.homOfVector (𝟙 _) (fun i ↦ specSection (p i.down.down))

/-- The closed point of `affinePlane k` with coordinates `p`. -/
def closedPoint [Field k] (p : Fin 2 → k) : affinePlane k :=
  pointHom p (IsLocalRing.closedPoint k)

variable {ι : Type u}

end AlgebraicGeometry.PuncturedAffinePlane

end

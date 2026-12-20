/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AffineSpace.ElementaryShear
public import Mathlib.Topology.JacobsonSpace
import Mathlib.Tactic.CrossRefAttribute

/-!
# Coordinates in residue fields of affine space

For a point of affine space over a field, `residueCoordinate` evaluates a standard
coordinate in the point's residue field. It pulls the coordinate back along the
canonical map from the spectrum of that field and identifies the resulting global
section with an element of the field.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AffineSpace

variable {k : Type u} [Field k] {n : ℕ}

/-- The value of an affine coordinate in the residue field of a point. -/
def residueCoordinate (x : 𝔸(ULift.{u} (Fin n); Spec (.of k))) (i : Fin n) :
    (𝔸(ULift.{u} (Fin n); Spec (.of k))).residueField x :=
  (Scheme.ΓSpecIso ((𝔸(ULift.{u} (Fin n); Spec (.of k))).residueField x)).hom
    (((𝔸(ULift.{u} (Fin n); Spec (.of k))).fromSpecResidueField x).appTop
      (coord (Spec (.of k)) (ULift.up i)))

end AlgebraicGeometry.AffineSpace

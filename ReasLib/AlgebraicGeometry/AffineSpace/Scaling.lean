/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import ReasLib.AlgebraicGeometry.MultiplicativeGroup
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.AlgebraicGeometry.GroupScheme.Action

@[expose] public section

open CategoryTheory AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj ModObj
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AffineSpace

/-- Affine line over a field `k`. -/
abbrev affineLine (k : Type u) [Field k] : Scheme.{u} :=
  𝔸(ULift.{u} (Fin 1); Spec (.of k))

/-- Affine line over `Spec (.of k)`, as an object of the slice. -/
abbrev affineLineOver (k : Type u) [Field k] : Over (Spec (.of k)) :=
  Scheme.asOver (affineLine k) (Spec (.of k))

end AlgebraicGeometry.AffineSpace

namespace AlgebraicGeometry

end AlgebraicGeometry

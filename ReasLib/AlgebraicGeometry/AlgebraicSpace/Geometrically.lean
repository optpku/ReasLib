/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Irreducible
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfBase
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Reduced
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent

/-!
# Geometrically reduced, connected, irreducible, and integral algebraic spaces

An algebraic space over a field `k` is geometrically reduced, connected, irreducible,
or integral when every field base change along `Spec K ⟶ Spec k` has the corresponding
property.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CommRingCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {k : Type u} [Field k]

namespace GeometricallyReduced

end GeometricallyReduced

namespace GeometricallyConnected

end GeometricallyConnected

namespace GeometricallyIrreducible

end GeometricallyIrreducible

namespace GeometricallyIntegral

end GeometricallyIntegral

variable {X : AlgebraicSpace (Spec (of k))}

namespace GeometricallyIntegral

end GeometricallyIntegral

end AlgebraicGeometry.AlgebraicSpace

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.FiniteEtale
public import ReasLib.CategoryTheory.Galois.Functoriality
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic

@[expose] public section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open scoped FintypeCatDiscrete

universe u

namespace AlgebraicGeometry.Scheme.GeometricPoint

variable {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]

end AlgebraicGeometry.Scheme.GeometricPoint

namespace AlgebraicGeometry.Scheme


end AlgebraicGeometry.Scheme

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Complexes.Isom

/-!
# Isomorphism presheaves of the category of complexes

The fibrewise Isom API is owned by the shared library and re-exported here for
consumers of the category of complexes in Situation 99.16.3.
-/

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.Functor
open AlgebraicGeometry.AlgebraicSpace.Complexes

universe u

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}
variable {f : X ⟶ B}  [AlgebraicSpace.Flat f]
  [AlgebraicSpace.FinitePresentation f]


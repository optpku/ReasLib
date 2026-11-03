/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsoOverClosedPoints.Excision

/-! # The excision functor at a finite family of closed points -/

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

universe u v

/- 0BHA::statement_repair::1 (spaces-resolve-equation-equivalence).
Base change along affine elementary étale neighbourhoods of pairwise distinct closed
points of a decent algebraic space defines a functor from morphisms that are
isomorphisms away from the selected finite family to families of morphisms that are
isomorphisms away from the distinguished neighbourhood points. The neighbourhoods
are shrunk so that the inverse image of the entire selected family is a singleton. -/


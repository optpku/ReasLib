/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.CategoryTheory.Monoidal.Cartesian.PseudoTorsor

@[expose] public section

open CategoryTheory
open scoped MonObj ModObj

universe u

namespace AlgebraicGeometry.GroupScheme

open CategoryTheory.Mod

variable (S : Scheme.{u}) (G : Grp (Over S)) (X : Mod (Over S) G.X)

end AlgebraicGeometry.GroupScheme

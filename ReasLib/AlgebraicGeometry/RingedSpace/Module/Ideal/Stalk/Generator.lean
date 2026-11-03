/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Ideal.Torsion
import Mathlib.Tactic.CrossRefAttribute

/-!
# Generators of ideal-sheaf stalks

This file packages the statement that an element generates the image ideal of an ideal-sheaf
stalk.  The predicate is independent of a local chart and uses the canonical image ideal in the
stalk ring.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.IdealSheaf

variable {X : RingedSpace.{u}}

namespace IsRegularPrincipal

end IsRegularPrincipal

end AlgebraicGeometry.RingedSpace.IdealSheaf

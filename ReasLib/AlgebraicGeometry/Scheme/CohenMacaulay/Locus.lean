/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay
public import ReasLib.RingTheory.CohenMacaulay.Module

/-!
# The Cohen–Macaulay locus

For a locally Noetherian scheme `X`, `Scheme.cohenMacaulayLocus` is the set
of points where the stalk of the structure sheaf is Cohen–Macaulay as a module
over itself.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- The Cohen-Macaulay locus of a locally Noetherian scheme is the set of points where the
local ring is Cohen-Macaulay as a module over itself. -/
def cohenMacaulayLocus (X : Scheme.{u}) [IsLocallyNoetherian X] : Set X :=
  {x | Module.CohenMacaulay (X.presheaf.stalk x) (X.presheaf.stalk x)}

end AlgebraicGeometry.Scheme

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Gorenstein

/-!
# The Gorenstein locus

For a scheme `X`, `Scheme.gorensteinLocus X` is the set of points at which the stalk
of the structure sheaf is a Gorenstein local ring. The definition applies to any scheme.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- The Gorenstein locus of a scheme is the set of points whose local rings are Gorenstein. -/
def gorensteinLocus (X : Scheme.{u}) : Set X :=
  {x | IsGorensteinLocalRing (X.presheaf.stalk x)}

end AlgebraicGeometry.Scheme

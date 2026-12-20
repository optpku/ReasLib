/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Scheme

/-!
# The type of schemes

`AlgebraicGeometry.SchemeObject` is an abbreviation for Mathlib's type of schemes
in a fixed universe. For schemes in universe `u`, this type itself lives in
`Type (u + 1)`.
-/

universe u

@[expose] public section

namespace AlgebraicGeometry

/-- The type of schemes in universe `u`. -/
abbrev SchemeObject : Type (u + 1) := Scheme.{u}

end AlgebraicGeometry

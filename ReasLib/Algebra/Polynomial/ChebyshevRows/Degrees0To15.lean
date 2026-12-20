/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Int.Notation

/-!
# First-kind Chebyshev coefficient rows for degrees 0–15

The lists `chebyshevRow0` through `chebyshevRow15` record the exact
integer coefficients of the first-kind Chebyshev polynomials of those degrees
in ascending order of powers. The first two rows encode `1` and `X`. The remaining rows encode the
polynomials given by `Tₙ₊₂ = 2 * X * Tₙ₊₁ - Tₙ`.
-/

@[expose] public section

namespace ADMM.UnitCircle.LowerCertificate.Data

/-- The integer coefficients of the first-kind Chebyshev polynomial of degree 0,
in ascending order of powers. -/
def chebyshevRow0 : List ℤ := [1]

/-- The integer coefficients of the first-kind Chebyshev polynomial of degree 1,
in ascending order of powers. -/
def chebyshevRow1 : List ℤ := [0, 1]

/-- The integer coefficients of the first-kind Chebyshev polynomial of degree 2,
in ascending order of powers. -/
def chebyshevRow2 : List ℤ := [(-1), 0, 2]

/-- The integer coefficients of the first-kind Chebyshev polynomial of degree 3,
in ascending order of powers. -/
def chebyshevRow3 : List ℤ := [0, (-3), 0, 4]

/-- The integer coefficients of the first-kind Chebyshev polynomial of degree 4,
in ascending order of powers. -/
def chebyshevRow4 : List ℤ := [1, 0, (-8), 0, 8]

/-- The integer coefficients of the first-kind Chebyshev polynomial of degree 5,
in ascending order of powers. -/
def chebyshevRow5 : List ℤ := [0, 5, 0, (-20), 0, 16]

/-- The integer coefficients of the first-kind Chebyshev polynomial of degree 6,
in ascending order of powers. -/
def chebyshevRow6 : List ℤ := [(-1), 0, 18, 0, (-48), 0, 32]

/-- The integer coefficients of the first-kind Chebyshev polynomial of degree 7,
in ascending order of powers. -/
def chebyshevRow7 : List ℤ := [0, (-7), 0, 56, 0, (-112), 0, 64]

/-- The integer coefficients of the first-kind Chebyshev polynomial of degree 8,
in ascending order of powers. -/
def chebyshevRow8 : List ℤ := [1, 0, (-32), 0, 160, 0, (-256), 0, 128]

/-- The integer coefficients of the first-kind Chebyshev polynomial of degree 9,
in ascending order of powers. -/
def chebyshevRow9 : List ℤ := [0, 9, 0, (-120), 0, 432, 0, (-576), 0, 256]

/-- The integer coefficients of the first-kind Chebyshev polynomial of degree 10,
in ascending order of powers. -/
def chebyshevRow10 : List ℤ := [(-1), 0, 50, 0, (-400), 0, 1120, 0, (-1280), 0, 512]

/-- The integer coefficients of the first-kind Chebyshev polynomial of degree 11,
in ascending order of powers. -/
def chebyshevRow11 : List ℤ := [0, (-11), 0, 220, 0, (-1232), 0, 2816, 0, (-2816), 0, 1024]

/-- The integer coefficients of the first-kind Chebyshev polynomial of degree 12,
in ascending order of powers. -/
def chebyshevRow12 : List ℤ := [1, 0, (-72), 0, 840, 0, (-3584), 0, 6912, 0, (-6144), 0, 2048]

/-- The integer coefficients of the first-kind Chebyshev polynomial of degree 13,
in ascending order of powers. -/
def chebyshevRow13 : List ℤ :=
  [0, 13, 0, (-364), 0, 2912, 0, (-9984), 0, 16640, 0, (-13312), 0, 4096]

/-- The integer coefficients of the first-kind Chebyshev polynomial of degree 14,
in ascending order of powers. -/
def chebyshevRow14 : List ℤ :=
  [(-1), 0, 98, 0, (-1568), 0, 9408, 0, (-26880), 0, 39424, 0, (-28672), 0, 8192]

/-- The integer coefficients of the first-kind Chebyshev polynomial of degree 15,
in ascending order of powers. -/
def chebyshevRow15 : List ℤ :=
  [0, (-15), 0, 560, 0, (-6048), 0, 28800, 0, (-70400), 0, 92160, 0, (-61440), 0, 16384]

end ADMM.UnitCircle.LowerCertificate.Data

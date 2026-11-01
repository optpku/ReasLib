module

public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import ReasLib.Analysis.Matrix.Frobenius

/-!
# Matrix trace compatibility imports

The entrywise trace pairing identities are provided by
`ReasLib.Analysis.Matrix.Frobenius`. Reexport that canonical interface here to preserve
the original linear algebra import path without introducing a second owner.
-/

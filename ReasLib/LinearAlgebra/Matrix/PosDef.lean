module

public import Mathlib.Algebra.Star.Module
public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import ReasLib.Analysis.Matrix.PosDef

/-!
# Positive definite matrix compatibility imports

The matrix cone definitions and membership lemmas are provided by
`ReasLib.Analysis.Matrix.PosDef`. Reexport that canonical interface here to preserve
the original linear algebra import path without introducing a second owner.
-/

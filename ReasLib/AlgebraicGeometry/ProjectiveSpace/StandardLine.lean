/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Coordinate
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.HilbertPolynomial
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Twist
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.IdealClosure
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import ReasLib.RingTheory.GradedAlgebra.Quotient

/-!
# The standard coordinate line in projective space

The closed subscheme `V₊(X_2, …, X_n) ⊂ ProjectiveSpace.scheme k n` for `1 ≤ n`,
realized as `Proj` of the corresponding homogeneous quotient, together with the
pushforward of the restriction of a twisting sheaf along that line.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.StandardLine

/-- The homogeneous coordinates `X_i` for `2 ≤ i` cutting out the standard
coordinate line in `ProjectiveSpace.scheme k n`. When `n = 1` this set is empty. -/
def generators (k : Type u) [Field k] (n : ℕ) :
    Set (MvPolynomial (Fin (n + 1)) k) :=
  Set.image (coordinate n : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k)
    {i : Fin (n + 1) | 2 ≤ (i : ℕ)}

end AlgebraicGeometry.ProjectiveSpace.StandardLine

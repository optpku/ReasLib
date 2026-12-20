/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Computability.Reduce
public import ReasLib.NumberTheory.Hilbert10.DifferenceSubstitutionPrimrec
public import ReasLib.NumberTheory.Hilbert10.FourSquaresPrimrec

/-!
# Many-one equivalence of natural and integer polynomial solvability

Replacing each integer variable by a difference of two natural variables gives a
computable reduction to natural solvability. In the reverse direction, a sum-of-squares
constraint for each original variable forces its value to be nonnegative in an
integer solution. Together the two computable transformations give a many-one
equivalence between the solvability predicates on polynomial codes.
-/

public section

namespace Hilbert10

open PolynomialCode

/-- **Integer solvability reduces to natural solvability.** The computable map is the difference
substitution, which converts integer root existence to natural root existence. -/
theorem intSolvable_manyOneReducible_natSolvable : IntSolvable ≤₀ NatSolvable :=
  ⟨subUV, computable_subUV, intSolvable_iff_natSolvable_subUV⟩

/-- **Natural solvability reduces to integer solvability.** The computable map is the four-square
transformation, which expresses the nonnegativity of each original variable by requiring it
to be a sum of four integer squares. -/
theorem natSolvable_manyOneReducible_intSolvable : NatSolvable ≤₀ IntSolvable :=
  ⟨fourSquares, computable_fourSquares, natSolvable_iff_intSolvable_fourSquares⟩

/-- **The two formulations have the same many-one degree.** Packaged with mathlib's
`ManyOneEquiv`, so that downstream results can transport reducibility facts along it. -/
theorem natSolvable_manyOneEquiv_intSolvable : ManyOneEquiv NatSolvable IntSolvable :=
  ⟨natSolvable_manyOneReducible_intSolvable, intSolvable_manyOneReducible_natSolvable⟩

end Hilbert10

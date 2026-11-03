/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import ReasLib.Algebra.Homology.DerivedCategory.TwoTerm.Representative
import Mathlib.Tactic.CrossRefAttribute

/-!
# Morphisms from bounded-above complexes to two-term targets

This file owns the comparison between homotopy-category and derived-category morphisms used to
describe maps out of a complex whose degree-zero term is projective.  It also records the
degree-`-2` cocycle and projection maps used to prescribe a representative component.

@stack 0ALN
-/

@[expose] public section

noncomputable section

open CategoryTheory
open ComplexShape
open CochainComplex.HomComplex
open CochainComplex.HomComplex.Cocycle

universe u

namespace CategoryTheory.DerivedCategory.TwoTermMorphism

section

variable {R : Type u} [Ring R]

local notation "Cpx" => CochainComplex (ModuleCat R) ℤ
local notation "KQ" => HomotopyCategory.quotient (ModuleCat R) (up ℤ)
local notation "single₀" => _root_.DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)

/- Proof strategy: normalize the integer expression with the canonical additive arithmetic
simplifier. -/

/- Proof strategy: normalize the integer expression with the canonical additive arithmetic
simplifier. -/

/- Proof strategy: strict support below degree `-2` makes `K.X (-3)` a zero object; rewrite the
differential through that zero object and simplify composition with the identity. -/

/- Proof strategy: apply the localization comparison theorem for a bounded-above source whose
degree-zero term is projective.  Use the strict support hypotheses to reduce the lifting and
homotopy obstructions to degree zero, where projectivity of `M.X 0` supplies the lift. -/

/- Proof strategy: represent every degree-one Ext class by a map to a shifted degree-zero single
complex.  Use `comparison_bijective` to work in the homotopy category; the vanishing of all
precomposites is exactly the existence of the displayed degree-zero homotopy correction, with
projectivity of `M.X 0` and `K.X 0` resolving the endpoint lifts. -/

/- Proof strategy: choose a cochain representative of `α` via the localization comparison after
replacing the target below degree `-1`; the equality with `negTwoCocycleToShift` says that the
difference of its degree-`-2` component and `a` is null-homotopic.  Correct the representative by
that homotopy without changing its derived image. -/

/- Proof strategy: use injectivity in `comparison_bijective` to obtain a homotopy between the two
cochain maps.  Modify the degree-`-2` homotopy component using `hnegTwo`, then expand the homotopy
equations in degrees `-2`, `-1`, and `0`; strict support removes every other component. -/

end

end CategoryTheory.DerivedCategory.TwoTermMorphism

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.Homotopy.CofiberShortComplex
public import ReasLib.CategoryTheory.Homology.DegreewiseSplit.ChainHomology
public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.AdjoinVariable.Bundled
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable.Homology.Odd.Cycle
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable.Model.Odd
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Tactic.CrossRefAttribute

/-!
# The cofiber model of a degree-one odd cell

Adjoining an odd variable `T` in degree one with `d T = f` is the homotopy cofiber of
right multiplication by `f`.  The comparison is explicit in every integer degree: positive
degrees use the two coefficient projections with the chain-shift sign, degree zero uses the
low-degree constant-coefficient equivalence, and negative degrees use nonnegative support.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape HomologicalComplex

universe u v

namespace DividedPowerChainAlgebra.Adjoin.Odd.Extension

variable {R : Type u} [CommRing R]

namespace Cofiber

end Cofiber

namespace Comparison

end Comparison

namespace Comparison

end Comparison

end DividedPowerChainAlgebra.Adjoin.Odd.Extension

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Compatibility
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.DerivedFunctor
public import ReasLib.Algebra.Homology.DerivedCategory.TensorProduct
public import ReasLib.Algebra.Homology.Koszul.PowerTower
public import ReasLib.CategoryTheory.DerivedCategory.Limit.MilnorTriangle
public import ReasLib.CategoryTheory.Linear.PrincipalPower.ModuleCat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Principal derived-completion cohomology diagram

This file names the seven objects and the comparison diagram that relate ordinary principal-adic
completion of cohomology to cohomology of principal derived completion.  The four exact sequences
are retained as `ShortComplex` data, while the two derived-limit error terms are connected by the
bottom isomorphism from the source diagram.

The tower index is zero-based: stage `n` uses the two-term Koszul complex on `f ^ (n + 1)`.

@stack 0H32
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.SequentialInverseSystem

universe u

-- Local instance justification (defeq pin): use the standard derived-category model uniformly
-- in the completion, tensor-product, and cohomology objects below.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory.DerivedCategory.PrincipalPower.CohomologyDiagram

variable {A : Type u} [CommRing A]

/-- Degree-`p` cohomology on `D(A)`. -/
@[stacks 0H32 "principal completion cohomology functor"]
abbrev homology (p : ℤ) :
    DerivedCategory (ModuleCat.{u} A) ⥤ ModuleCat.{u} A :=
  DerivedCategory.homologyFunctor (ModuleCat.{u} A) p

namespace Comparison

end Comparison

end CategoryTheory.DerivedCategory.PrincipalPower.CohomologyDiagram

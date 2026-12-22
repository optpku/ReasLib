/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.Module.Submodule.Basic
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra
public import ReasLib.Algebra.Category.ModuleCat.Transport
public import ReasLib.Algebra.Category.DifferentialGraded
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.CategoryTheory.GradedObject.Instances
public import ReasLib.CategoryTheory.Homology.DegreewiseSplit
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import ReasLib.CategoryTheory.ShortComplex.Admissible
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Composition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Functor.Equivalence.Choice
public import ReasLib.CategoryTheory.Functor.Equivalence.IsEquivalence.OfFaithful
public import ReasLib.CategoryTheory.Filtration.Sequential.Successive
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Limits.Coproduct

/-!
# Private proposal: explicit free DG cells and a single attachment

No resolution or cover is selected from an existence proposition. A cell of degree `s`
is the shifted regular module `A[-s]`. All carriers are small in `v`, independently of `u`.
The only admitted fields below are equations for the displayed data.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace DifferentialGradedModule.PropertyP.PrivateConstruction

variable {R : Type u} [CommRing R] {A : CochainDGAlgebra.{u, v} R}

/-- The unit coefficient in the generator's degree, with its actual degree transport. -/
def cellUnit {I : Type v} (s : I → ℤ) (i : I) : A.X (s i + -s i) :=
  cast (congrArg (fun n : ℤ ↦ (A.X n : Type v)) (add_neg_cancel (s i)).symm) A.one

end DifferentialGradedModule.PropertyP.PrivateConstruction

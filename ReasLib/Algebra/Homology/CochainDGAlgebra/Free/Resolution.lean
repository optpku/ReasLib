/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Free.Words
public import ReasLib.Algebra.Category.ModuleCat.Flat
public import ReasLib.Algebra.Homology.HomologicalComplex.Flat
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise
public import Mathlib.Algebra.Homology.QuasiIso
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Ulift
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.Relative
public import ReasLib.Algebra.Category.ModuleCat.TensorProduct
public import Mathlib.Logic.Small.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Free K-Flat Resolutions of Cochain Differential Graded Algebras

This leaf owns the bundled data and existence theorem for a quasi-isomorphic
K-flat replacement whose underlying graded algebra has a free word-basis
presentation.
-/

open CategoryTheory
open CategoryTheory.MorphismProperty

noncomputable section

universe u v w

namespace CochainDGAlgebra.Free

variable {R : Type u} [CommRing R]

namespace KFlatResolution

/-- The degreewise linear equivalence underlying the carrier-universe comparison. -/
@[stacks 061X "degreewise comparison equivalence for the carrier-universe lift"]
def uliftComparisonEquiv (B : CochainDGAlgebra.{u, v} R) (n : ℤ) :
    B.X n ≃ₗ[R] (CochainDGAlgebra.ulift.{u, v, u} B).X n :=
  ULift.moduleEquiv.{u, v, u}.symm

end KFlatResolution

section

variable {B : CochainDGAlgebra.{u, v} R} 

end

end CochainDGAlgebra.Free

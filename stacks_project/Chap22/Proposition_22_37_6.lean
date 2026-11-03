/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.DerivedMorita.KernelEquivalence
import StacksCheckRecall

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedCategory

universe u v

variable {R : Type u} [CommRing R]
variable (A B : CochainDGAlgebra.{u, v} R)
variable (hA : A.IsConcentratedInDegreeZero) 

/- Proposition 22.37.6 (09SA): an `R`-linear triangulated equivalence between the derived
categories of `A` and `B`, with `A` concentrated in degree zero and `B` K-flat, admits a
differential graded `(A, B)`-bimodule satisfying the compact-generator and shifted self-Hom
conditions of Lemma 22.37.2. -/

/- The comparison in condition (3) is the canonical map induced by the left action. -/

/- The equivalence criterion retains the Morita-kernel certificate for direct tensor reuse. -/

/- The reusable categorical conclusion is the compact-generator equivalence criterion. -/


/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyI.KInjective
import StacksCheckRecall

@[expose] public section

open CategoryTheory DifferentialGradedCategory DifferentialGradedModule
open scoped DifferentialGradedCategory

universe u v

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

/- Lemma 22.21.2 (09KS): if `N` is acyclic and `I` has property `(I)`, then every morphism
`N ⟶ I` is zero in the homotopy category of right DG `A`-modules. -/


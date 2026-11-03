/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.PropertyP.Resolution
import StacksCheckRecall

@[expose] public section

universe u v w

open DifferentialGradedBimodule

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, v} R) (B : CochainDGAlgebra.{u, w} R)

/- Lemma 22.28.4 (0FQK): every DG `(A, B)`-bimodule admits a quasi-isomorphic property P
resolution by a DG bimodule filtered by shifts of the regular enveloping module. -/


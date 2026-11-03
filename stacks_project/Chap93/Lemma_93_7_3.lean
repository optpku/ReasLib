/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.GradedAlgebra.Tangent
import StacksCheckRecall

@[expose] public section

open CategoryTheory Functor
open GradedAlgebra FiniteProjectiveGradedAlgebraCat

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable (Λ)

/- Lemma 93.7.3 (1)
Infinitesimal automorphisms of the trivial graded deformation correspond uniquely to
homogeneous degree-zero derivations, by the map id + εD.
-/

/- Lemma 93.7.3 (2)
For a finitely generated locally finite graded algebra, the degree-zero derivations
form a finite-dimensional vector space.
-/

/- Lemma 93.7.3 (3)
The tangent space of the deformation category of a finitely generated locally finite
graded algebra is finite-dimensional.
-/


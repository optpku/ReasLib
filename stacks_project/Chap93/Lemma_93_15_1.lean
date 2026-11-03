/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.IsolatedSingularities
import StacksCheckRecall

@[expose] public section

open CategoryTheory Algebra PrimeSpectrum RingPairCat RingHom.SquareZeroExtension
open scoped BasedFunctor

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {P : Type u} [CommRing P] [Algebra k P]
variable {ι : Type u} [Finite ι]
variable [henselianPairInclusion.IsRightAdjoint]

/- Lemma 93.15.1: for a finite-type algebra smooth away from finitely many
maximal ideals, localization, henselization, and completion give smooth maps
of deformation categories and isomorphisms on finite-dimensional tangent spaces. -/


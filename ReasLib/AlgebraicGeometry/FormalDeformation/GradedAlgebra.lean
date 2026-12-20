/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Residue
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.RingTheory.GradedAlgebra.FiniteProjective

/-!
# Finite projective graded algebras over Artinian local bases

The category of finite projective graded algebras with base-change-isomorphism morphisms,
its projection to Artinian local algebras, and the slice at a residue-field algebra.
-/

@[expose] public section

open CategoryTheory Functor
open scoped TensorProduct

universe u

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/-- An Artinian local base together with a finite projective commutative graded algebra. -/
def FiniteProjectiveGradedAlgebraCat :=
  Σ' base : ArtinianLocalAlgCat Λ k, FiniteProjectiveGradedAlgebra base.carrier

namespace FiniteProjectiveGradedAlgebraCat

variable {Λ k}

/-- The Artinian local base of a graded algebra. -/
def base (P : FiniteProjectiveGradedAlgebraCat Λ k) : ArtinianLocalAlgCat Λ k := P.1

/-- The finite projective graded algebra over the stored base. -/
def algebra (P : FiniteProjectiveGradedAlgebraCat Λ k) :
    FiniteProjectiveGradedAlgebra P.base.carrier := P.2

/-- Pair an Artinian local algebra with a finite projective graded algebra over it. -/
def of (A : ArtinianLocalAlgCat Λ k) (P : FiniteProjectiveGradedAlgebra A.carrier) :
    FiniteProjectiveGradedAlgebraCat Λ k := ⟨A, P⟩

namespace Hom

end Hom

variable (Λ)

/-- A graded algebra over the residue field, paired with the residue-field base. -/
def ofResidue (P : FiniteProjectiveGradedAlgebra k) : FiniteProjectiveGradedAlgebraCat Λ k :=
  of (ArtinianLocalAlgCat.residue Λ k) P

variable (k)

end FiniteProjectiveGradedAlgebraCat

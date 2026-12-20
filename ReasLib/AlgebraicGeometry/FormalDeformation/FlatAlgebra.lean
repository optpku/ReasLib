/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Residue
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic

/-!
# Category of flat algebras over `ArtinianLocalAlgCat`

Objects are pairs `(A, P)` with `A` in `ArtinianLocalAlgCat` and `P` a
commutative flat `A`-algebra. Morphisms are pairs `(f, g)` with `g` an
`f`-linear ring map inducing the canonical base-change isomorphism.
-/

@[expose] public section

open CategoryTheory Functor
open scoped TensorProduct

universe u

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/-- Flat commutative algebras over varying Artinian local bases. -/
def FlatAlgebraCat : Type (u + 1) :=
  Σ A : ArtinianLocalAlgCat Λ k, { P : CommAlgCat.{u} A.carrier // Module.Flat A.carrier P }

namespace FlatAlgebraCat

variable {Λ k}

/-- The Artinian local base of a flat algebra. -/
def base (X : FlatAlgebraCat Λ k) : ArtinianLocalAlgCat Λ k := X.1

/-- The carrier of a flat algebra over an Artinian local base. -/
def algebra (X : FlatAlgebraCat Λ k) : Type u := X.2.1.carrier

/-- The categorical carrier has its stored commutative ring structure. -/
instance commRing (X : FlatAlgebraCat Λ k) : CommRing X.algebra :=
  X.2.1.commRing

/-- The categorical carrier has its stored algebra structure over the base. -/
instance isAlgebra (X : FlatAlgebraCat Λ k) : Algebra X.base.carrier X.algebra :=
  X.2.1.algebra

/-- The categorical carrier is flat over its stored base. -/
instance isFlat (X : FlatAlgebraCat Λ k) : Module.Flat X.base.carrier X.algebra :=
  X.2.2

/-- Pair an Artinian local algebra with a flat commutative algebra over it. -/
def of (A : ArtinianLocalAlgCat Λ k) (P : Type u) [CommRing P] [isAlgebra : Algebra A.carrier P]
    [isFlat : Module.Flat A.carrier P] : FlatAlgebraCat Λ k :=
  ⟨A, CommAlgCat.of A.carrier P, inferInstance⟩

/-- A flat-algebra object is flat over its stored base. -/
theorem spec (X : FlatAlgebraCat Λ k) : Module.Flat X.base.carrier X.algebra :=
  X.isFlat

namespace Hom

end Hom

variable (Λ k)

/-- A commutative residue-field algebra determines a flat algebra over the residue base. -/
def ofResidue (P : Type u) [CommRing P] [Algebra k P] : FlatAlgebraCat Λ k :=
  of (ArtinianLocalAlgCat.residue Λ k) P
    (isAlgebra := inferInstanceAs (Algebra k P))
    (isFlat := inferInstanceAs (Module.Flat k P))

/-- The base of a residue-field algebra is the residue object. -/
theorem ofResidue_base (P : Type u) [CommRing P] [Algebra k P] :
    (ofResidue Λ k P).base = ArtinianLocalAlgCat.residue Λ k := rfl

end FlatAlgebraCat

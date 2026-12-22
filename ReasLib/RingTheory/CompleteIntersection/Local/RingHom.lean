/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.RingHomProperties
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.LocalGeneration
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.RingTheory.Regular.RegularSequence
public import ReasLib.RingTheory.Sequence.Koszul.Family

@[expose] public section

open scoped TensorProduct

/-!
# Local Complete Intersection Ring Homomorphisms

This leaf owns the presentation-theoretic local-complete-intersection property
of an arbitrary commutative ring homomorphism.

@stack 07CZ
@stack 07D0
-/

universe u v w

namespace RingHom

noncomputable section

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]

/-- Polynomial generators for a ring homomorphism, using the canonical algebra structure induced
by the map. This is the map-first adapter to mathlib's `Algebra.Generators`. -/
@[stacks 07D0 "polynomial presentation of a ring homomorphism"]
abbrev Generators (f : A →+* B) (ι : Type w) : Type (max u v w) :=
  @Algebra.Generators A B ι _ _ f.toAlgebra

namespace Generators

/-- The kernel ideal of a polynomial presentation of a ring homomorphism. -/
@[stacks 07CZ "kernel of a polynomial presentation"]
noncomputable abbrev ker {f : A →+* B} {ι : Type w} (P : f.Generators ι) :
    Ideal (MvPolynomial ι A) :=
  @Algebra.Generators.ker A B ι _ _ f.toAlgebra P

end Generators

namespace IsLocalCompleteIntersection

/-- The empty polynomial algebra over `A` is canonically equivalent to `A`. -/
@[stacks 07D0 "empty polynomial algebra"]
noncomputable def empty_polynomial_algEquiv (A : Type u) [CommRing A] :
    MvPolynomial (Fin 0) A ≃ₐ[A] A :=
  (MvPolynomial.renameEquiv A (_root_.finZeroEquiv' : Fin 0 ≃ PEmpty.{u + 1})).trans
    (MvPolynomial.isEmptyAlgEquiv A PEmpty.{u + 1})

/-- The identity map has the empty finite polynomial presentation. -/
@[stacks 07D0 "empty presentation of the identity map"]
noncomputable def empty_identity_presentation (A : Type u) [CommRing A] :
    (RingHom.id A).Generators (Fin 0) :=
  Algebra.Generators.ofAlgHom
    (empty_polynomial_algEquiv A).toAlgHom
    (empty_polynomial_algEquiv A).surjective

end IsLocalCompleteIntersection

end

end RingHom

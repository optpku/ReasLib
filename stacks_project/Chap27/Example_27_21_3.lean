/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.DegreeOneCounterexample
import StacksCheckRecall

@[expose] public section

universe u v w z

#check (MvPolynomial.standardGrading :
  ∀ (σ : Type u) (R : Type v) [CommRing R],
    ℕ → Submodule R (MvPolynomial σ R))

#check (GradedAlgebra.Quotient.grading :
  ∀ {ι : Type u} {R : Type v} {A : Type w}
    [CommSemiring R] [Ring A] [Algebra R A],
    (ι → Submodule R A) → (J : Ideal A) → [J.IsTwoSided] → ι →
      Submodule R (A ⧸ J))

#check (GradedAlgebra.Quotient.spanSingletonGradedAlgebra :
  ∀ {ι : Type u} {R : Type v} {A : Type w}
    [CommSemiring R] [Ring A] [Algebra R A]
    (𝒜 : ι → Submodule R A) [DecidableEq ι] [AddMonoid ι]
    [GradedAlgebra 𝒜] {a : A}
    [(Ideal.span ({a} : Set A)).IsTwoSided],
    SetLike.IsHomogeneousElem 𝒜 a →
      GradedAlgebra (GradedAlgebra.Quotient.grading 𝒜 (Ideal.span ({a} : Set A))))

section

variable {A : Type u} {σ : Type v}
variable [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]

#check (AlgebraicGeometry.Proj.basicOpen :
  ∀ (𝒜 : ℕ → σ) [GradedRing 𝒜], A → (AlgebraicGeometry.Proj 𝒜).Opens)

end

#check (IsSymmetricAlgebra :
  ∀ {R : Type u} {M : Type v} {A : Type w}
    [CommSemiring R] [AddCommMonoid M] [Module R M]
    [CommSemiring A] [Algebra R A],
    (M →ₗ[R] A) → Prop)

namespace AlgebraicGeometry.Proj.DegreeOneCounterexample

#check (AlgebraicGeometry.Proj.DegreeOneCounterexample.Coordinate : Type)

#check (AlgebraicGeometry.Proj.DegreeOneCounterexample.baseIdeal :
  ∀ (k : Type u) [Field k], Ideal (MvPolynomial Coordinate k))

#check (AlgebraicGeometry.Proj.DegreeOneCounterexample.BaseRing :
  ∀ (k : Type u) [Field k], Type u)

#check (AlgebraicGeometry.Proj.DegreeOneCounterexample.FreeModule :
  ∀ (k : Type u) [Field k], Type u)

#check (AlgebraicGeometry.Proj.DegreeOneCounterexample.relationVector :
  ∀ (k : Type u) [Field k], FreeModule k)

#check (AlgebraicGeometry.Proj.DegreeOneCounterexample.relationSubmodule :
  ∀ (k : Type u) [Field k], Submodule (BaseRing k) (FreeModule k))

#check (AlgebraicGeometry.Proj.DegreeOneCounterexample.PresentedModule :
  ∀ (k : Type u) [Field k], Type u)

#check (AlgebraicGeometry.Proj.DegreeOneCounterexample.witness :
  ∀ (k : Type u) [Field k], PresentedModule k)

#check (AlgebraicGeometry.Proj.DegreeOneCounterexample.PolynomialRing :
  ∀ (k : Type u) [Field k], Type u)

#check (AlgebraicGeometry.Proj.DegreeOneCounterexample.symmetricRelation :
  ∀ (k : Type u) [Field k], PolynomialRing k)

#check (AlgebraicGeometry.Proj.DegreeOneCounterexample.symmetricIdeal :
  ∀ (k : Type u) [Field k], Ideal (PolynomialRing k))

#check (AlgebraicGeometry.Proj.DegreeOneCounterexample.SymmetricPresentation :
  ∀ (k : Type u) [Field k], Type u)

#check (AlgebraicGeometry.Proj.DegreeOneCounterexample.symmetricQuotientMap :
  ∀ (k : Type u) [Field k], PolynomialRing k →ₐ[BaseRing k] SymmetricPresentation k)

#check (AlgebraicGeometry.Proj.DegreeOneCounterexample.grading :
  ∀ (k : Type u) [Field k], ℕ → Submodule (BaseRing k) (SymmetricPresentation k))

#check (AlgebraicGeometry.Proj.DegreeOneCounterexample.witnessPolynomial :
  ∀ (k : Type u) [Field k], PolynomialRing k)

#check (AlgebraicGeometry.Proj.DegreeOneCounterexample.linearPolynomial :
  ∀ (k : Type u) [Field k], FreeModule k → PolynomialRing k)

#check (AlgebraicGeometry.Proj.DegreeOneCounterexample.shiftOneGrading :
  ∀ (k : Type u) [Field k], ℕ → Submodule (BaseRing k) (SymmetricPresentation k))

#check (AlgebraicGeometry.Proj.DegreeOneCounterexample.xClass :
  ∀ (k : Type u) [Field k], SymmetricPresentation k)

#check (AlgebraicGeometry.Proj.DegreeOneCounterexample.yClass :
  ∀ (k : Type u) [Field k], SymmetricPresentation k)

#check (AlgebraicGeometry.Proj.DegreeOneCounterexample.xyClass :
  ∀ (k : Type u) [Field k], SymmetricPresentation k)

end AlgebraicGeometry.Proj.DegreeOneCounterexample

/- Example 27.21.3: the canonical degree-one map from an explicitly presented module to the
two-chart global-section model of its degree-one twist need not be injective. -/


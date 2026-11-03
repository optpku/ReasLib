/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.PowerQuotient
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u v

section

variable (k : Type u) [Field k]

/- Remark 27.8.5: for `S = k[x, y, z]` and
`M = S / (x^100, y^100, z^100)`, the canonical map from `M₀` to the global sections of its
associated sheaf is not bijective. -/

/- The associated sheaf of the displayed quotient is zero. -/

/- The degree-zero piece of the displayed quotient is canonically the coefficient field. -/

end

section AlgebraicClosure

variable {σ : Type u} {k : Type v} [CommRing k]
variable (e : ℕ+)

/- The relation ideal in the adopted algebraic construction. -/
#check
  (MvPolynomial.PowerQuotient.relationIdeal (σ := σ) (k := k) e :
    Ideal (MvPolynomial σ k))

/- The concrete coordinate-power quotient. -/
#check
  (MvPolynomial.PowerQuotient.Quotient (σ := σ) (k := k) e :
    Type (max u v))

/- The canonical quotient map. -/
#check
  (MvPolynomial.PowerQuotient.quotientMap (σ := σ) (k := k) e :
    MvPolynomial σ k →ₐ[k]
      MvPolynomial.PowerQuotient.Quotient (σ := σ) (k := k) e)

/- Homogeneity of the relation ideal. -/

/- The quotient grading. -/
#check
  (MvPolynomial.PowerQuotient.grading (σ := σ) (k := k) e :
    ℕ → Submodule k
      (MvPolynomial.PowerQuotient.Quotient (σ := σ) (k := k) e))

/- The graded-algebra structure on the quotient. -/

/- Evaluation at the origin. -/
#check
  (MvPolynomial.PowerQuotient.zeroEval (σ := σ) (k := k) :
    MvPolynomial σ k →ₐ[k] k)

/- Descent of evaluation at the origin through the quotient. -/

/- The quotient augmentation. -/

/- The representative-level augmentation formula. -/

/- The map from degree zero to the coefficient ring. -/

/- The constant-polynomial map into degree zero. -/
#check
  (MvPolynomial.PowerQuotient.baseToDegreeZero (σ := σ) (k := k) e :
    k →ₗ[k] MvPolynomial.PowerQuotient.grading (σ := σ) (k := k) e 0)

/- One inverse law for the degree-zero maps. -/

/- The other inverse law for the degree-zero maps. -/

/- The natural-degree-zero linear equivalence. -/

/- The representative-level formula for the degree-zero equivalence. -/

/- The integer-indexed quotient grading. -/
#check
  (MvPolynomial.PowerQuotient.integerGrading (σ := σ) (k := k) e :
    ℤ → Submodule k
      (MvPolynomial.PowerQuotient.Quotient (σ := σ) (k := k) e))

/- The canonical graded scalar action on the quotient grading. -/

end AlgebraicClosure

section AssociatedModuleClosure

variable {R : Type u} {A M : Type v} [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup M] [Module R M] [Module A M]
variable (𝒜 : ℕ → Submodule R A) (ℳ : ℤ → Submodule R M)
variable [SetLike.GradedSMul 𝒜 ℳ] [GradedAlgebra 𝒜]

/- The associated module sheaf in the generalized two-universe interface. -/

/- The generic map from degree zero to global sections. -/

/- The generic vanishing criterion for an associated module sheaf. -/

variable (x : AlgebraicGeometry.Proj 𝒜)
variable {U V : ((AlgebraicGeometry.Proj 𝒜).Opens)ᵒᵖ} (i : U ⟶ V)

/- Naturality of point evaluation in the generic associated-module construction. -/

end AssociatedModuleClosure

section ProjectiveClosure

variable {σ : Type u} {k : Type v} [CommRing k] [Fintype σ]
variable (e : ℕ+)

/- The irrelevant-ideal annihilator estimate. -/

/- The associated sheaf of the coordinate-power quotient. -/

/- The canonical degree-zero section map of the coordinate-power quotient. -/

end ProjectiveClosure

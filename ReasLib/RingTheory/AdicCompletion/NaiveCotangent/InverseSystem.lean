/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.HomologicalComplex.ModIdeal.Change
public import ReasLib.Algebra.Homology.HomologicalComplex.ModIdeal.Tensor
public import ReasLib.Algebra.Homology.HomologicalComplex.Restriction
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.CategoryTheory.Pro.Sequential.Shift
public import ReasLib.RingTheory.Ideal.Quotient.Map
public import ReasLib.RingTheory.Ideal.Quotient.Pow
public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent

/-!
# Inverse systems of completed and stagewise naive cotangent complexes

The ordinary reductions of a completed Jacobian complex and the Jacobian
complexes of the quotient presentations form inverse systems. Their canonical
comparison is induced by coefficient and relation reduction.
-/

@[expose] public section

open CategoryTheory HomologicalComplex.ModIdeal MvPolynomial Opposite
open scoped ChangeOfRings

noncomputable section

universe u

namespace Algebra.NaiveCotangent.Adic

variable {A B ι : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (I : Ideal A)
variable (P : Presentation A B I ι)

/-- The extended power `I^{n+1} B` used as the stage-`n` adic ideal. -/
abbrev stageIdeal (n : ℕ) : Ideal B :=
  (I ^ (n + 1)).map (algebraMap A B)

/-- The positive adic quotient ring `A ⧸ I^{n+1}`. -/
abbrev stageBase (n : ℕ) : Type u :=
  A ⧸ (I ^ (n + 1))

/-- The positive adic quotient ring `B ⧸ I^{n+1} B`. -/
abbrev stageRing (n : ℕ) : Type u :=
  B ⧸ stageIdeal I n

/-- The canonical algebra structure `A_{n+1} → B_{n+1}`. -/
instance stageAlgebra (n : ℕ) : Algebra (stageBase I n) ((B ⧸ stageIdeal I n)) :=
  Ideal.Quotient.mapAlgebra (algebraMap A B) (I ^ (n + 1))

/-- Images of the completed presentation variables in `B_{n+1}`. -/
def stageVal (n : ℕ) : ι → (B ⧸ stageIdeal I n) :=
  fun i ↦
    Ideal.Quotient.mk (stageIdeal I n)
      (P.toAlgHom
        (AdicCompletion.of (polynomialIdeal A I ι) (MvPolynomial ι A) (MvPolynomial.X i)))

/-- The induced polynomial presentation map `(A_{n+1})[x_ι] → B_{n+1}`. -/
def stageAlgHom (n : ℕ) :
    MvPolynomial ι (stageBase I n) →ₐ[stageBase I n] (B ⧸ stageIdeal I n) :=
  aeval (stageVal I P n)

/-- The kernel of polynomial evaluation at an adic stage. -/
abbrev stageKernel (n : ℕ) : Ideal (MvPolynomial ι (stageBase I n)) :=
  RingHom.ker (stageAlgHom I P n)

/-- The conormal module of stage evaluation, extended to the target quotient ring. -/
def stageConormal (n : ℕ) : ModuleCat (B ⧸ stageIdeal I n) :=
  (ModuleCat.extendScalars (stageAlgHom I P n).toRingHom).obj
    (ModuleCat.of _ (stageKernel I P n).Cotangent)

private def stageJacobianOnKerValue (n : ℕ) (g : stageKernel I P n) :
    (ModuleCat.restrictScalars (stageAlgHom I P n).toRingHom).obj
      (ModuleCat.of _ (ι → (B ⧸ stageIdeal I n))) :=
  fun i ↦ stageAlgHom I P n (MvPolynomial.pderiv i g.val)

/-- Coefficientwise polynomial transition `(A_{n+2})[x_ι] → (A_{n+1})[x_ι]`. -/
def stagePolyMap (n : ℕ) :
    MvPolynomial ι (stageBase I (n + 1)) →+* MvPolynomial ι (stageBase I n) :=
  MvPolynomial.map (algebraMap (stageBase I (n + 1)) (stageBase I n))

private def conormalDescend {R S : Type u} [CommRing R] [CommRing S]
    (J : Ideal R) (f : R →+* S) (M : ModuleCat S)
    (g : J →ₗ[R] (ModuleCat.restrictScalars f).obj M)
    (hg : (J • ⊤ : Submodule R J) ≤ LinearMap.ker g) :
    ModuleCat.of R J.Cotangent ⟶ (ModuleCat.restrictScalars f).obj M :=
  ModuleCat.ofHom (X := ModuleCat.of R J.Cotangent)
    (Y := (ModuleCat.restrictScalars f).obj M) (Submodule.liftQ _ g hg)

end Algebra.NaiveCotangent.Adic

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent.Obstruction
public import ReasLib.RingTheory.AdicCompletion.Polynomial.LinearApproximation
public import ReasLib.RingTheory.AdicCompletion.TopologicallyFiniteType

/-!
# Correcting and descending lifts of adic algebra maps
-/

@[expose] public section

noncomputable section

universe u

namespace Algebra.NaiveCotangent.Adic

variable {A B C ι : Type u} [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra A C]

/-- A corrected completed evaluation whose reduction kills the presentation
kernel descends to an algebra map from the presented algebra. -/
def improveAlgHom {I : Ideal A} [IsAdicComplete (I.map (algebraMap A C)) C]
    (P : Presentation A B I ι) {n' : ℕ} (ψ : polynomialCompletion A I ι →ₐ[A] C)
    (δ : ι → C)
    (hker : RingHom.ker P.toAlgHom.toRingHom ≤
      RingHom.ker
        ((Ideal.Quotient.mkₐ A ((I.map (algebraMap A C)) ^ (2 * n'))).comp
          (aevalShift ψ (fun i ↦ -δ i))).toRingHom) :
    B →ₐ[A] C ⧸ (I.map (algebraMap A C)) ^ (2 * n') :=
  AlgHom.liftOfSurjective P.toAlgHom P.surjective
    ((Ideal.Quotient.mkₐ A ((I.map (algebraMap A C)) ^ (2 * n'))).comp
      (aevalShift ψ (fun i ↦ -δ i))) hker

end Algebra.NaiveCotangent.Adic

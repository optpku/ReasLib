/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.Computational
public import ReasLib.Complexity.PolynomialTime

/-!
# Certificates for co-NP

A `CoNPWitnessSystem` gives a certificate type for each decision instance, a
polynomial bound on certificate size in terms of the instance size, and a
verifier whose time bound is polynomial in the combined encoding size. An
instance has an accepting certificate exactly when its answer is false.
A decision problem belongs to co-NP when such a system exists.
-/

@[expose] public section

/-- A co-NP witness system for a decision problem consists of dependent certificates, a polynomial-time verifier, a polynomial size bound, and the negative-instance acceptance equivalence. -/
structure CoNPWitnessSystem (D : DecisionProblem) where
  Certificate : D.Instance → Type
  certificateEncodingSize : (i : D.Instance) → Certificate i → ℕ
  verify :
    PolynomialTimeMap
      (Sigma Certificate)
      Bool
      (fun x ↦ D.encodingSize x.1 + certificateEncodingSize x.1 x.2)
      (fun _ ↦ (1 : ℕ))
  certificateBound : Polynomial ℕ
  certificateEncodingSize_le :
    ∀ i : D.Instance, ∀ c : Certificate i,
      certificateEncodingSize i c ≤ certificateBound.eval (D.encodingSize i)
  accepts_iff_no :
    ∀ i : D.Instance,
      D.answer i = false ↔ ∃ c : Certificate i, verify.toFun ⟨i, c⟩ = true

namespace CoNPWitnessSystem

variable {D : DecisionProblem}

/-- Construct a co-NP witness system from certificate data, a verifier, a polynomial certificate bound, and its negative-instance correctness law. -/
def ofVerifier
    (Certificate : D.Instance → Type)
    (certificateEncodingSize : (i : D.Instance) → Certificate i → ℕ)
    (verify :
      PolynomialTimeMap
        (Sigma Certificate)
        Bool
        (fun x ↦ D.encodingSize x.1 + certificateEncodingSize x.1 x.2)
        (fun _ ↦ (1 : ℕ)))
    (certificateBound : Polynomial ℕ)
    (certificateEncodingSize_le :
      ∀ i : D.Instance, ∀ c : Certificate i,
        certificateEncodingSize i c ≤ certificateBound.eval (D.encodingSize i))
    (accepts_iff_no :
      ∀ i : D.Instance,
        D.answer i = false ↔ ∃ c : Certificate i, verify.toFun ⟨i, c⟩ = true) :
    CoNPWitnessSystem D where
  Certificate := Certificate
  certificateEncodingSize := certificateEncodingSize
  verify := verify
  certificateBound := certificateBound
  certificateEncodingSize_le := certificateEncodingSize_le
  accepts_iff_no := accepts_iff_no

/-- Existence of an accepting verifier certificate characterizes negative instances. -/
theorem verify_iff_no
    (A : CoNPWitnessSystem D)
    (i : D.Instance) :
    D.answer i = false ↔ ∃ c : A.Certificate i, A.verify.toFun ⟨i, c⟩ = true :=
  A.accepts_iff_no i

end CoNPWitnessSystem

namespace DecisionProblem

/-- A decision problem is in co-NP when it has a polynomially bounded witness system whose verifier characterizes negative instances. -/
def inCoNP (D : DecisionProblem) : Prop :=
  Nonempty (CoNPWitnessSystem D)

/-- The co-NP predicate is definitionally the existence of a witness system. -/
theorem inCoNP_iff
    (D : DecisionProblem) :
    D.inCoNP ↔ Nonempty (CoNPWitnessSystem D) :=
  Iff.rfl

end DecisionProblem


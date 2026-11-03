/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.RingTheory.Extension.Generators
public import ReasLib.RingTheory.Extension.Cotangent.ExtOne
public import ReasLib.RingTheory.RingHom.SquareZero.Diagram

/-!
# Canonical obstruction of a relative square-zero diagram

The obstruction is the quotient class obtained by comparing polynomial
evaluations of chosen generator lifts.
-/

@[expose] public section

noncomputable section

universe u

open RingHom
open MvPolynomial
open Algebra Algebra.Generators Algebra.Extension
open RingHom.SquareZeroExtension

namespace RingHom.SquareZeroExtension

variable {A₁' A₁ B₁ N₁ : Type u} {A₂' A₂ B₂ N₂ : Type u}
variable [CommRing A₁'] [CommRing A₁] [CommRing B₁] [Algebra A₁ B₁]
variable [CommRing A₂'] [CommRing A₂] [CommRing B₂] [Algebra A₂ B₂]
variable [AddCommGroup N₁] [Module B₁ N₁] [Module A₁ N₁] [IsScalarTower A₁ B₁ N₁]
variable [AddCommGroup N₂] [Module B₂ N₂] [Module A₂ N₂] [IsScalarTower A₂ B₂ N₂]
variable {π₁ : A₁' →+* A₁} [π₁.IsSquareZeroExtension]
variable {π₂ : A₂' →+* A₂} [π₂.IsSquareZeroExtension]
variable {c₁ : KernelModule π₁ →ₗ[A₁] N₁}
variable {c₂ : KernelModule π₂ →ₗ[A₂] N₂}
variable {S₁ : Solution (B := B₁) (N := N₁) π₁ c₁} {S₂ : Solution (B := B₂) (N := N₂) π₂ c₂}

/-- Coefficientwise lift of a polynomial along a set-theoretic section of a square-zero
surjection. -/
def liftPoly (π : A₁' →+* A₁) [hπ : π.IsSquareZeroExtension] :
    MvPolynomial B₁ A₁ → MvPolynomial B₁ A₁' :=
  fun p ↦ p.support.sum fun d ↦ monomial d (Function.surjInv hπ.surjective (p.coeff d))

/-- `liftPoly` changes coefficients along a section of π. -/
theorem liftPoly_coeff (π : A₁' →+* A₁) [hπ : π.IsSquareZeroExtension]
    (p : MvPolynomial B₁ A₁) (d : B₁ →₀ ℕ) :
    (d ∈ p.support →
      (liftPoly π p).coeff d = Function.surjInv hπ.surjective (p.coeff d)) ∧
      (d ∉ p.support → (liftPoly π p).coeff d = 0) := by
  classical
  constructor
  · intro hd
    simp [liftPoly, coeff_sum, coeff_monomial, hd]
  · intro hd
    simp [liftPoly, coeff_sum, coeff_monomial, hd]

/-- The coefficientwise section projects back to the original polynomial. -/
theorem liftPoly_map (π : A₁' →+* A₁) [hπ : π.IsSquareZeroExtension]
    (p : MvPolynomial B₁ A₁) :
    MvPolynomial.map π (liftPoly π p) = p := by
  classical
  apply MvPolynomial.ext
  intro d
  rw [coeff_map]
  by_cases hd : d ∈ p.support
  · rw [(liftPoly_coeff π p d).1 hd]
    exact Function.rightInverse_surjInv hπ.surjective _
  · rw [(liftPoly_coeff π p d).2 hd, map_zero]
    exact (notMem_support_iff.mp hd).symm

namespace RelativeDiagram

/-- A set-theoretic section of the front projection B'₁ → B₁. -/
def generatorLiftFront :
    -- Local instance justification (proof-local temporary data): bundled `S₁.commRing` is not globally registered on the structure Solution.
    letI := S₁.commRing
    B₁ → S₁.carrier :=
  -- Local instance justification (proof-local temporary data): bundled `S₁.commRing` is not globally registered on the structure Solution.
  letI := S₁.commRing
  -- Local instance justification (proof-local temporary data): bundled `S₁.isSquareZero` is not globally registered on the structure Solution.
  letI := S₁.isSquareZero
  Function.surjInv S₁.isSquareZero.surjective

/-- The chosen front generator lift projects to the original generator. -/
theorem generatorLiftFront_spec (b : B₁) :
    S₁.toB (generatorLiftFront b) = b := by
  letI := S₁.commRing
  letI := S₁.isSquareZero
  change S₁.toB (Function.surjInv S₁.isSquareZero.surjective b) = b
  exact Function.rightInverse_surjInv S₁.isSquareZero.surjective b

/-- A set-theoretic lift of g along the back projection B'₂ → B₂. -/
def generatorLiftBack (D : RelativeDiagram S₁ S₂) :
    -- Local instance justification (proof-local temporary data): bundled `S₂.commRing` is not globally registered on the structure Solution.
    letI := S₂.commRing
    B₁ → S₂.carrier :=
  -- Local instance justification (proof-local temporary data): bundled `S₂.commRing` is not globally registered on the structure Solution.
  letI := S₂.commRing
  -- Local instance justification (proof-local temporary data): bundled `S₂.isSquareZero` is not globally registered on the structure Solution.
  letI := S₂.isSquareZero
  fun e ↦ Function.surjInv S₂.isSquareZero.surjective (D.g e)

/-- The chosen back generator lift projects to its connecting image. -/
theorem generatorLiftBack_spec (D : RelativeDiagram S₁ S₂) (b : B₁) :
    S₂.toB (generatorLiftBack D b) = D.g b := by
  letI := S₂.commRing
  letI := S₂.isSquareZero
  change S₂.toB (Function.surjInv S₂.isSquareZero.surjective (D.g b)) = D.g b
  exact Function.rightInverse_surjInv S₂.isSquareZero.surjective (D.g b)

/-- The A'₁-algebra map A'₁[B₁] → B'₁ determined by front generator lifts. -/
def evalFront :
    -- Local instance justification (proof-local temporary data): bundled `S₁.commRing` is not globally registered on the structure Solution.
    letI := S₁.commRing
    MvPolynomial B₁ A₁' →+* S₁.carrier :=
  -- Local instance justification (proof-local temporary data): bundled `S₁.commRing` is not globally registered on the structure Solution.
  letI := S₁.commRing
  eval₂Hom S₁.fromA' generatorLiftFront

/-- The A'₁-algebra map A'₁[B₁] → B'₂ determined by back generator lifts. -/
def evalBack (D : RelativeDiagram S₁ S₂) :
    -- Local instance justification (proof-local temporary data): bundled `S₂.commRing` is not globally registered on the structure Solution.
    letI := S₂.commRing
    MvPolynomial B₁ A₁' →+* S₂.carrier :=
  -- Local instance justification (proof-local temporary data): bundled `S₂.commRing` is not globally registered on the structure Solution.
  letI := S₂.commRing
  eval₂Hom (S₂.fromA'.comp D.t') (generatorLiftBack D)

/-- Front evaluation of a lifted cotangent representative lands in ker(B'₁ → B₁). -/
theorem evalFront_lift_mem_ker (D : RelativeDiagram S₁ S₂)
    (f : (Generators.self A₁ B₁).toExtension.Cotangent) :
    -- Local instance justification (proof-local temporary data): bundled `S₁.commRing` is not globally registered on the structure Solution.
    letI := S₁.commRing
    S₁.toB (evalFront (liftPoly π₁
      (Function.surjInv Cotangent.mk_surjective f).1)) = 0 := by
  letI := S₁.commRing
  letI := S₁.isSquareZero
  let x := Function.surjInv Cotangent.mk_surjective f
  let p' := liftPoly π₁ x.1
  have hx : MvPolynomial.aeval (R := A₁) (Generators.self A₁ B₁).val x.1 = 0 :=
    Generators.aeval_val_eq_zero x.2
  change S₁.toB (MvPolynomial.eval₂Hom S₁.fromA' generatorLiftFront p') = 0
  rw [MvPolynomial.map_eval₂Hom]
  simp_rw [generatorLiftFront_spec]
  rw [S₁.comm_right]
  change MvPolynomial.eval₂Hom ((algebraMap A₁ B₁).comp π₁)
    (fun b : B₁ => b) p' = 0
  rw [← MvPolynomial.eval₂Hom_map_hom π₁ (fun b : B₁ => b)
    (algebraMap A₁ B₁) p']
  rw [liftPoly_map]
  have hid : (fun b : B₁ => b) = (_root_.id : B₁ → B₁) := rfl
  rw [hid]
  simpa [MvPolynomial.aeval_def, Generators.self, id] using hx

/-- Back evaluation of a lifted cotangent representative lands in ker(B'₂ → B₂). -/
theorem evalBack_lift_mem_ker (D : RelativeDiagram S₁ S₂)
    (f : (Generators.self A₁ B₁).toExtension.Cotangent) :
    -- Local instance justification (proof-local temporary data): bundled `S₂.commRing` is not globally registered on the structure Solution.
    letI := S₂.commRing
    S₂.toB (evalBack D (liftPoly π₁
      (Function.surjInv Cotangent.mk_surjective f).1)) = 0 := by
  letI := S₂.commRing
  letI := S₂.isSquareZero
  let x := Function.surjInv Cotangent.mk_surjective f
  let p' := liftPoly π₁ x.1
  have hx : MvPolynomial.aeval (R := A₁) (Generators.self A₁ B₁).val x.1 = 0 :=
    Generators.aeval_val_eq_zero x.2
  change S₂.toB (MvPolynomial.eval₂Hom (S₂.fromA'.comp D.t')
    (generatorLiftBack D) p') = 0
  rw [MvPolynomial.map_eval₂Hom]
  simp_rw [generatorLiftBack_spec]
  rw [← RingHom.comp_assoc, S₂.comm_right]
  rw [RingHom.comp_assoc, D.comm_base]
  change MvPolynomial.eval₂Hom
    (((algebraMap A₂ B₂).comp D.t).comp π₁) (D.g) p' = 0
  rw [← D.comm_alg]
  rw [← MvPolynomial.eval₂Hom_map_hom π₁ (D.g : B₁ → B₂)
    (D.g.comp (algebraMap A₁ B₁)) p']
  rw [liftPoly_map]
  rw [← MvPolynomial.map_eval₂Hom (algebraMap A₁ B₁) (fun b : B₁ => b)
    D.g x.1]
  have hid : (fun b : B₁ => b) = (_root_.id : B₁ → B₁) := rfl
  rw [hid]
  simpa [MvPolynomial.aeval_def, Generators.self, id] using congrArg D.g hx

/-- The restricted Hom space of conormal representatives. -/
abbrev ConormalMaps (D : RelativeDiagram S₁ S₂) : Type u :=
  -- Local instance justification (noncanonical choice): conormal coefficients use N₂ restricted along D.g.
  letI := moduleRestrict D
  (Generators.self A₁ B₁).toExtension.Cotangent →ₗ[B₁] N₂

/-- The coefficient group containing the canonical obstruction class. -/
abbrev ObstructionGroup (D : RelativeDiagram S₁ S₂) : Type u :=
  -- Local instance justification (noncanonical choice): the obstruction group uses the N₂ action restricted along D.g.
  letI := moduleRestrict D
  extOneNaiveCotangent A₁ B₁ N₂

end RelativeDiagram

end SquareZeroExtension

end RingHom

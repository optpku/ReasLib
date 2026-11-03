/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.AssociatedGraded.Basic
public import stacks_project.Chap10.«10_69_0_1».QuasiRegularMonomialAction

@[expose] public section

open Polynomial
open scoped BigOperators TensorProduct Pointwise

universe u v

noncomputable section

namespace RingTheory.Sequence

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

-- TODO(10.69.0.1): show the degree-zero inclusion is quotient-linear over `R / J`; the current
-- failure is a scalar-compatibility elaboration issue for `map_smul_of_tower`.

/-- Helper for 10.69.0.1: transporting a stage element along an equality of degrees does not
change its underlying module element. -/
theorem quasiRegularStage_cast_coe
    (rs : List R) {n n' : ℕ} (h : n = n')
    (x : quasiRegularStage rs M n) :
    (((cast (congrArg (fun k ↦ ↥(quasiRegularStage rs M k)) h) x :
      quasiRegularStage rs M n') : M)) = x := by
  cases h
  rfl

/-- Helper for 10.69.0.1: quotienting commutes with transport between equal-degree internal
pieces. -/
theorem quasiRegularAssociatedGradedInternalPiece_cast_mk
    (rs : List R) {n n' : ℕ} (h : n = n')
    (x : quasiRegularStage rs M n) :
    (Submodule.Quotient.mk
      (cast (congrArg (fun k ↦ ↥(quasiRegularStage rs M k)) h) x) :
      QuasiRegular.internalPiece (M := M) rs n') =
      cast (congrArg (QuasiRegular.internalPiece (M := M) rs) h)
        (Submodule.Quotient.mk x : QuasiRegular.internalPiece (M := M) rs n) := by
  cases h
  rfl

/-- Helper for 10.69.0.1: `DirectSum.lof` is unchanged by transporting the homogeneous piece along
an equality of degrees. -/
theorem quasiRegularAssociatedGraded_lof_cast
    (rs : List R) {n n' : ℕ} (h : n = n')
    (z : QuasiRegular.internalPiece (M := M) rs n) :
    DirectSum.lof (R ⧸ Ideal.ofList rs) ℕ
      (QuasiRegular.internalPiece (M := M) rs) n'
      (cast (congrArg (QuasiRegular.internalPiece (M := M) rs) h) z) =
    DirectSum.lof (R ⧸ Ideal.ofList rs) ℕ
      (QuasiRegular.internalPiece (M := M) rs) n z := by
  cases h
  rfl

/-- Helper for 10.69.0.1: the homogeneous generator `DirectSum.lof` ignores the normalization
transport from `|e|` to `0 + |e|`. -/
theorem quasiRegularAssociatedGraded_lof_cast_zero_add
    (rs : List R) (e : Fin rs.length →₀ ℕ)
    (z : QuasiRegular.internalPiece (M := M) rs (quasiRegularTotalDegree e)) :
    DirectSum.lof (R ⧸ Ideal.ofList rs) ℕ
      (QuasiRegular.internalPiece (M := M) rs)
      (0 + quasiRegularTotalDegree e)
      ((cast (congrArg (QuasiRegular.internalPiece (M := M) rs)
        (QuasiRegular.monomialDegree_zero_add e)) z)) =
    DirectSum.lof (R ⧸ Ideal.ofList rs) ℕ
      (QuasiRegular.internalPiece (M := M) rs)
      (quasiRegularTotalDegree e) z := by
  -- Keep the direct-sum transport tied to the same canonical degree equality.
  let h := QuasiRegular.monomialDegree_zero_add e
  change
    DirectSum.lof (R ⧸ Ideal.ofList rs) ℕ
      (QuasiRegular.internalPiece (M := M) rs)
      (0 + quasiRegularTotalDegree e)
      (cast (congrArg (QuasiRegular.internalPiece (M := M) rs) h) z) =
    DirectSum.lof (R ⧸ Ideal.ofList rs) ℕ
      (QuasiRegular.internalPiece (M := M) rs)
      (quasiRegularTotalDegree e) z
  exact quasiRegularAssociatedGraded_lof_cast (M := M) rs h z

-- Proof sketch: a monomial acts on the degree-zero piece by multiplication with the corresponding
-- monomial weight, landing in the graded piece indexed by its total degree.

/-- Stacks `061P`: the polynomial module on the left-oriented tensor source. -/
@[stacks 061P "left-oriented comparison source module"]
noncomputable abbrev quasiRegularSequenceAssociatedGradedSourceModule
    (N : Type v) [AddCommGroup N] [Module R N] (rs : List R) :
    Module (MvPolynomial (Fin rs.length) (R ⧸ Ideal.ofList rs))
      (TensorProduct (R ⧸ Ideal.ofList rs)
        (MvPolynomial (Fin rs.length) (R ⧸ Ideal.ofList rs))
        (N ⧸ ((Ideal.ofList rs) • ⊤ : Submodule R N))) :=
  TensorProduct.leftModule

/-- Stacks `061P`: the polynomial module on the textbook right-oriented tensor source, shared with
`QuasiRegular.comparisonSourceModule`. -/
@[stacks 061P "right-oriented comparison source module"]
noncomputable abbrev quasiRegularSequenceAssociatedGradedTextbookSourceModule
    (N : Type v) [AddCommGroup N] [Module R N] (rs : List R) :
    Module (MvPolynomial (Fin rs.length) (R ⧸ Ideal.ofList rs))
      ((N ⧸ ((Ideal.ofList rs) • ⊤ : Submodule R N)) ⊗[R ⧸ Ideal.ofList rs]
        MvPolynomial (Fin rs.length) (R ⧸ Ideal.ofList rs)) :=
  QuasiRegular.comparisonSourceModule (M := N) rs

/-- The tensor-commutation map from the textbook source
`M / J M ⊗_{R / J} (R / J)[X₁, ..., X_c]` to the base-change source
`(R / J)[X₁, ..., X_c] ⊗_{R / J} M / J M`.

This chapter name is a reducible view of the ReasLib comparison-source owner; the module
instances are deliberately shared so downstream linear maps remain definitionally compatible. -/
noncomputable abbrev quasiRegularSequenceAssociatedGradedSourceComm
    (N : Type v) [AddCommGroup N] [Module R N] (rs : List R) :
    ((N ⧸ ((Ideal.ofList rs) • ⊤ : Submodule R N)) ⊗[R ⧸ Ideal.ofList rs]
      MvPolynomial (Fin rs.length) (R ⧸ Ideal.ofList rs)) →ₗ[
        MvPolynomial (Fin rs.length) (R ⧸ Ideal.ofList rs)]
      TensorProduct (R ⧸ Ideal.ofList rs)
        (MvPolynomial (Fin rs.length) (R ⧸ Ideal.ofList rs))
        (N ⧸ ((Ideal.ofList rs) • ⊤ : Submodule R N)) :=
  QuasiRegular.comparisonSourceComm (M := N) rs

/-- Helper for 10.69.0.1: the source commutation map swaps a quotient representative and a
monomial simple tensor in the textbook tensor-product source. -/
theorem quasiRegularSequenceAssociatedGradedSourceComm_tmul
    (N : Type v) [AddCommGroup N] [Module R N] (rs : List R)
    (m : N) (e : Fin rs.length →₀ ℕ) :
    quasiRegularSequenceAssociatedGradedSourceComm N rs
        (Submodule.Quotient.mk m ⊗ₜ[R ⧸ Ideal.ofList rs]
          MvPolynomial.monomial e (1 : R ⧸ Ideal.ofList rs)) =
      (MvPolynomial.monomial e (1 : R ⧸ Ideal.ofList rs)) ⊗ₜ[R ⧸ Ideal.ofList rs]
        Submodule.Quotient.mk m := by
  simpa using QuasiRegular.comparisonSourceComm_tmul (M := N) rs m
    (MvPolynomial.monomial e (1 : R ⧸ Ideal.ofList rs))

#check @quasiRegularSequenceAssociatedGradedSourceComm

#check @QuasiRegular.comparisonSourceComm

end RingTheory.Sequence

end

/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.RationalCanonical.Existence
import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

/-!
# Rational Canonical Form: `K[X]` Module Bridge

The polynomial action induced by a matrix gives a finite torsion module over
`K[X]`. Splitting off a positive-exponent PID summand gives a companion block
and a complementary tail. A separate Unit-head bridge supplies the one-index
steps used in the conditional rational canonical form results.
-/

universe u v

namespace MatDecompFormal.Instances

open Matrix
open Polynomial
open MatDecompFormal.Framework
open scoped Polynomial

/--
The canonical `K[X]`-module attached to a matrix `A`: the underlying `K`-space
is `ι → K`, and `X` acts by `Matrix.toLin' A`.
-/
abbrev RationalCanonicalMatrixPolynomialModule
    (K : Type v) (ι : Type u) [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) : Type _ :=
  Module.AEval' (Matrix.toLin' A)

/--
Finiteness and torsion of the matrix polynomial module. The characteristic
polynomial of `Matrix.toLin' A` annihilates every vector by Cayley–Hamilton.
-/
structure RationalCanonicalPolynomialModuleData
    (K : Type v) (ι : Type u) [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) where
  finite_over_KX :
    Module.Finite K[X] (RationalCanonicalMatrixPolynomialModule K ι A)
  torsion_over_KX :
    Module.IsTorsion K[X] (RationalCanonicalMatrixPolynomialModule K ι A)

/--
If the matrix index type is nonempty, the canonical `K[X]`-module is nontrivial.
The proof only transports the nontriviality of the underlying `K`-space
`ι → K` across `Module.AEval'.of`, so it stays over bare `[Field K]`.
-/
theorem rationalCanonicalMatrixPolynomialModule_nontrivial_of_nonempty
    {K : Type v} {ι : Type u} [Field K] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι K) :
    Nontrivial (RationalCanonicalMatrixPolynomialModule K ι A) := by
  classical
  let e := Module.AEval'.of (Matrix.toLin' A)
  have hsrc : Nontrivial (ι → K) := inferInstance
  exact e.injective.nontrivial

/--
The canonical `K[X]`-module attached to a matrix is torsion, by
Cayley-Hamilton.
-/
theorem rationalCanonicalMatrixPolynomialModule_torsion
    {K : Type v} {ι : Type u} [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) :
    Module.IsTorsion K[X] (RationalCanonicalMatrixPolynomialModule K ι A) := by
  intro x
  let p : K[X] := (Matrix.toLin' A).charpoly
  have hp_nzd : p ∈ nonZeroDivisors K[X] :=
    (LinearMap.charpoly_monic (Matrix.toLin' A)).mem_nonZeroDivisors
  refine ⟨⟨p, hp_nzd⟩, ?_⟩
  have hpzero : p • x = 0 := by
    apply (Module.AEval'.of (Matrix.toLin' A)).symm.injective
    rw [Module.AEval.of_symm_smul]
    have hEnd : aeval (Matrix.toLin' A) p = 0 := by
      simpa [p] using LinearMap.aeval_self_charpoly (Matrix.toLin' A)
    simpa [hEnd]
  simp [p] at hpzero ⊢
  exact hpzero

/-- The finite torsion polynomial module facts for a square matrix. -/
def rationalCanonicalPolynomialModuleData
    {K : Type v} {ι : Type u} [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) :
    RationalCanonicalPolynomialModuleData K ι A where
  finite_over_KX := inferInstance
  torsion_over_KX := rationalCanonicalMatrixPolynomialModule_torsion A

/--
Associated generators give linearly equivalent quotients by their principal
power spans.
-/
private theorem quotient_span_singleton_pow_equiv_of_associated
    {R : Type v} [CommRing R] {a b : R} (h : Associated a b) (n : Nat) :
    Nonempty <|
      (R ⧸ Submodule.span R {b ^ n}) ≃ₗ[R]
        (R ⧸ Submodule.span R {a ^ n}) := by
  classical
  have hpow : Associated (a ^ n) (b ^ n) := h.pow_pow
  have hspan : Submodule.span R {b ^ n} = Submodule.span R {a ^ n} := by
    ext x
    constructor
    · intro hx
      rw [Submodule.mem_span_singleton] at hx ⊢
      rcases hx with ⟨c, rfl⟩
      have hdvd : a ^ n ∣ c * b ^ n :=
        (Associated.dvd_iff_dvd_left hpow).mpr
          ⟨c, by simp [mul_comm]⟩
      rcases hdvd with ⟨d, hd⟩
      exact ⟨d, by simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hd.symm⟩
    · intro hx
      rw [Submodule.mem_span_singleton] at hx ⊢
      rcases hx with ⟨c, rfl⟩
      have hdvd : b ^ n ∣ c * a ^ n :=
        (Associated.dvd_iff_dvd_left hpow.symm).mpr
          ⟨c, by simp [mul_comm]⟩
      rcases hdvd with ⟨d, hd⟩
      exact ⟨d, by simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hd.symm⟩
  exact ⟨Submodule.quotEquivOfEq _ _ hspan⟩

/--
As a `K`-vector space, the quotient `K[X] ⧸ (p)` is definitionally the
`AdjoinRoot p` model used for companion-block power bases.
-/
private noncomputable def quotient_span_singleton_equiv_adjoinRoot_restrictScalars
    {K : Type v} [Field K] (p : K[X]) :
    (K[X] ⧸ K[X] ∙ p) ≃ₗ[K] AdjoinRoot p :=
  LinearEquiv.refl K _

/--
Under the standard `K`-linear identification `K[X] ⧸ (p) ≃ AdjoinRoot p`, the
`K[X]` action of `X` becomes multiplication by the adjoined root.
-/
private theorem quotient_span_singleton_equiv_adjoinRoot_restrictScalars_X_smul
    {K : Type v} [Field K] (p : K[X])
    (x : K[X] ⧸ K[X] ∙ p) :
    quotient_span_singleton_equiv_adjoinRoot_restrictScalars p ((Polynomial.X : K[X]) • x) =
      AdjoinRoot.root p * quotient_span_singleton_equiv_adjoinRoot_restrictScalars p x := by
  classical
  refine Submodule.Quotient.induction_on _ x ?_
  intro q
  change AdjoinRoot.mk p ((Polynomial.X : K[X]) * q) =
    AdjoinRoot.root p * AdjoinRoot.mk p q
  rw [← AdjoinRoot.mk_X]
  rfl

/-- Equal polynomials give the same `AdjoinRoot` model as a `K`-vector space. -/
private noncomputable def adjoinRootLinearEquivOfEq
    {K : Type v} [Field K] {p q : K[X]} (h : p = q) :
    AdjoinRoot p ≃ₗ[K] AdjoinRoot q := by
  subst h
  exact LinearEquiv.refl K _

/--
The equality transport between `AdjoinRoot` models preserves multiplication by
the adjoined root.
-/
private theorem adjoinRootLinearEquivOfEq_root_mul
    {K : Type v} [Field K] {p q : K[X]} (h : p = q)
    (x : AdjoinRoot p) :
    adjoinRootLinearEquivOfEq h (AdjoinRoot.root p * x) =
      AdjoinRoot.root q * adjoinRootLinearEquivOfEq h x := by
  subst h
  rfl

/--
Concrete PID decomposition of the canonical `K[X]`-module attached to a matrix.

The index type, irreducible factors, exponents, and linear equivalence are the
data supplied by `Module.equiv_directSum_of_isTorsion`.  This is still module
data, not a direct matrix proof; later bridge layers must turn one cyclic
summand at a time into the one-index head-tail descent step.
-/
structure RationalCanonicalPolynomialModuleDecompositionData
    (K : Type v) (ι : Type u) [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) where
  idx : Type v
  fintype_idx : Fintype idx
  prime : idx → K[X]
  prime_irreducible : ∀ i, Irreducible (prime i)
  exponent : idx → Nat
  decomposition :
    Nonempty <|
      RationalCanonicalMatrixPolynomialModule K ι A ≃ₗ[K[X]]
        DirectSum idx (fun i => K[X] ⧸ K[X] ∙ prime i ^ exponent i)

/--
Selected effective cyclic summand from the PID decomposition.

The PID theorem may present summands with an exponent field that is not yet
filtered for recursive descent.  This structure records the specific summand
to remove in the next block step, together with the positivity facts needed for
a genuine companion block.
-/
structure RationalCanonicalSelectedCyclicSummand
    (K : Type v) (ι : Type u) [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K)
    (decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A) where
  selected : decomposition.idx
  exponent_pos : 0 < decomposition.exponent selected
  cyclic_factor : K[X]
  cyclic_factor_monic : cyclic_factor.Monic
  cyclic_factor_associated :
    Associated cyclic_factor (decomposition.prime selected)
  annihilator : K[X]
  annihilator_eq :
    annihilator = cyclic_factor ^ decomposition.exponent selected
  annihilator_monic : annihilator.Monic
  annihilator_natDegree_pos : 0 < annihilator.natDegree
  quotient_equiv :
    Nonempty <|
      (K[X] ⧸ K[X] ∙ decomposition.prime selected ^ decomposition.exponent selected) ≃ₗ[K[X]]
        (K[X] ⧸ K[X] ∙ cyclic_factor ^ decomposition.exponent selected)

/--
The raw selected PID quotient is `K`-linearly equivalent to the `AdjoinRoot`
model of the normalized selected cyclic factor power.
-/
noncomputable def RationalCanonicalSelectedCyclicSummand.quotientEquivCyclicFactorAdjoinRoot
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    (K[X] ⧸
        K[X] ∙ decomposition.prime selected.selected ^
          decomposition.exponent selected.selected)
      ≃ₗ[K]
        AdjoinRoot
          (selected.cyclic_factor ^ decomposition.exponent selected.selected) := by
  classical
  let eK :
      (K[X] ⧸
          K[X] ∙ decomposition.prime selected.selected ^
            decomposition.exponent selected.selected)
        ≃ₗ[K]
          (K[X] ⧸
            K[X] ∙ selected.cyclic_factor ^
              decomposition.exponent selected.selected) :=
    (Classical.choice selected.quotient_equiv).restrictScalars K
  exact eK.trans
    (quotient_span_singleton_equiv_adjoinRoot_restrictScalars
      (selected.cyclic_factor ^ decomposition.exponent selected.selected))

/--
The raw selected PID quotient is `K`-linearly equivalent to the `AdjoinRoot`
model of the selected monic annihilator.
-/
noncomputable def RationalCanonicalSelectedCyclicSummand.quotientEquivAdjoinRoot
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    (K[X] ⧸
        K[X] ∙ decomposition.prime selected.selected ^
          decomposition.exponent selected.selected)
      ≃ₗ[K] AdjoinRoot selected.annihilator :=
  selected.quotientEquivCyclicFactorAdjoinRoot.trans
    (adjoinRootLinearEquivOfEq selected.annihilator_eq.symm)

/--
The selected quotient-to-normalized-`AdjoinRoot` identification sends the
`K[X]` action of `X` to multiplication by the normalized adjoined root.
-/
theorem RationalCanonicalSelectedCyclicSummand.quotientEquivCyclicFactorAdjoinRoot_X_smul
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition)
    (x :
      K[X] ⧸
        K[X] ∙ decomposition.prime selected.selected ^
          decomposition.exponent selected.selected) :
    selected.quotientEquivCyclicFactorAdjoinRoot ((Polynomial.X : K[X]) • x) =
      AdjoinRoot.root
          (selected.cyclic_factor ^ decomposition.exponent selected.selected) *
        selected.quotientEquivCyclicFactorAdjoinRoot x := by
  classical
  let eKX :=
    Classical.choice selected.quotient_equiv
  let p : K[X] :=
    selected.cyclic_factor ^ decomposition.exponent selected.selected
  have he :
      eKX ((Polynomial.X : K[X]) • x) =
        (Polynomial.X : K[X]) • eKX x := by
    simpa using eKX.map_smul (Polynomial.X : K[X]) x
  have hp :
      quotient_span_singleton_equiv_adjoinRoot_restrictScalars p
          ((Polynomial.X : K[X]) • (eKX x)) =
        AdjoinRoot.root p *
          quotient_span_singleton_equiv_adjoinRoot_restrictScalars p (eKX x) :=
    quotient_span_singleton_equiv_adjoinRoot_restrictScalars_X_smul p (eKX x)
  simpa [RationalCanonicalSelectedCyclicSummand.quotientEquivCyclicFactorAdjoinRoot,
    p, eKX, he] using hp

/--
The selected quotient-to-`AdjoinRoot` identification sends the `K[X]` action of
`X` to multiplication by the selected adjoined root.
-/
theorem RationalCanonicalSelectedCyclicSummand.quotientEquivAdjoinRoot_X_smul
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition)
    (x :
      K[X] ⧸
        K[X] ∙ decomposition.prime selected.selected ^
          decomposition.exponent selected.selected) :
    selected.quotientEquivAdjoinRoot ((Polynomial.X : K[X]) • x) =
      AdjoinRoot.root selected.annihilator *
        selected.quotientEquivAdjoinRoot x := by
  classical
  let p : K[X] :=
    selected.cyclic_factor ^ decomposition.exponent selected.selected
  let e := selected.quotientEquivCyclicFactorAdjoinRoot
  have hcyc :
      e ((Polynomial.X : K[X]) • x) =
        AdjoinRoot.root p * e x := by
    simpa [e, p] using
      selected.quotientEquivCyclicFactorAdjoinRoot_X_smul x
  have hroot :=
    adjoinRootLinearEquivOfEq_root_mul selected.annihilator_eq.symm (e x)
  change
    adjoinRootLinearEquivOfEq selected.annihilator_eq.symm (e ((Polynomial.X : K[X]) • x)) =
      AdjoinRoot.root selected.annihilator *
        adjoinRootLinearEquivOfEq selected.annihilator_eq.symm (e x)
  rw [hcyc]
  exact hroot

/--
A selection of a positive-exponent cyclic summand for each PID decomposition
of a matrix module on a nonempty finite ordered index type.
-/
structure RationalCanonicalSelectedCyclicSummandBridge
    (K : Type v) [Field K] : Type (max (u + 1) (v + 1)) where
  select :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
      (A : Matrix ι ι K) →
        RationalCanonicalPolynomialModuleData K ι A →
          (decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A) →
            RationalCanonicalSelectedCyclicSummand K ι A decomposition

/-- An index with positive exponent in a PID decomposition of the matrix module. -/
structure RationalCanonicalEffectiveSummandIndex
    (K : Type v) (ι : Type u) [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K)
    (decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A) where
  selected : decomposition.idx
  exponent_pos : 0 < decomposition.exponent selected

/--
A selection of a positive-exponent index for each PID decomposition of a
matrix module on a nonempty finite ordered index type.
-/
structure RationalCanonicalEffectiveSummandIndexBridge
    (K : Type v) [Field K] : Type (max (u + 1) (v + 1)) where
  choose :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
      (A : Matrix ι ι K) →
        RationalCanonicalPolynomialModuleData K ι A →
          (decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A) →
            RationalCanonicalEffectiveSummandIndex K ι A decomposition

/--
If all PID exponents are zero, every cyclic quotient in the decomposition is
subsingleton.
-/
private theorem quotients_subsingleton_of_exponents_zero
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    (decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A)
    (hall_zero : ∀ i, decomposition.exponent i = 0) :
    ∀ i, Subsingleton
      (K[X] ⧸ K[X] ∙ decomposition.prime i ^ decomposition.exponent i) := by
  intro i
  have hp : decomposition.prime i ^ decomposition.exponent i = 1 := by
    rw [hall_zero i, pow_zero]
  rw [hp]
  exact Submodule.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_one (α := K[X]))

/--
Split a dependent product of modules into evaluation at the selected index and
restriction to the complementary indices.
-/
private noncomputable def piSelectedComplementEquiv
    (R : Type v) [Semiring R]
    {ι : Type u} [DecidableEq ι]
    (β : ι → Type v) [∀ i, AddCommMonoid (β i)] [∀ i, Module R (β i)]
    (selected : ι) :
    ((i : ι) → β i) ≃ₗ[R]
      β selected × ((j : { i : ι // i ≠ selected }) → β j.1) where
  toEquiv := Equiv.piSplitAt selected β
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Split a finite direct sum into its selected summand and the sum over its complement. -/
private noncomputable def directSumSelectedComplementEquiv
    (R : Type v) [Semiring R]
    {ι : Type u} [fι : Fintype ι] [DecidableEq ι]
    (β : ι → Type v) [∀ i, AddCommMonoid (β i)] [∀ i, Module R (β i)]
    (selected : ι) :
    DirectSum ι β ≃ₗ[R]
      β selected × DirectSum { i : ι // i ≠ selected } (fun j => β j.1) :=
  (DirectSum.linearEquivFunOnFintype R ι β).trans <|
    (piSelectedComplementEquiv R β selected).trans <|
      LinearEquiv.prodCongr (LinearEquiv.refl R (β selected))
        (DirectSum.linearEquivFunOnFintype R
          { i : ι // i ≠ selected } (fun j => β j.1)).symm

/--
The raw `K[X]`-linear selected/complement split before identifying the selected
quotient with `AdjoinRoot` over `K`.
-/
noncomputable def rationalCanonicalSelectedRawAmbientSplit
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    RationalCanonicalMatrixPolynomialModule K ι A ≃ₗ[K[X]]
      (K[X] ⧸ K[X] ∙
          decomposition.prime selected.selected ^
            decomposition.exponent selected.selected) ×
        DirectSum { i : decomposition.idx // i ≠ selected.selected }
          (fun j => K[X] ⧸ K[X] ∙ decomposition.prime j.1 ^ decomposition.exponent j.1) := by
  classical
  exact
    (Classical.choice decomposition.decomposition).trans <|
      directSumSelectedComplementEquiv K[X] (fι := decomposition.fintype_idx)
        (fun i : decomposition.idx =>
          K[X] ⧸ K[X] ∙ decomposition.prime i ^ decomposition.exponent i)
        selected.selected

/--
Split the canonical matrix `K[X]`-module, after a PID decomposition and selected
effective summand, into the selected `AdjoinRoot` cyclic block and the remaining
PID summands.  This is the ambient module equivalence from which the eventual
matrix change-of-basis data for the cyclic block step should be built.
-/
noncomputable def rationalCanonicalSelectedAmbientSplit
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    RationalCanonicalMatrixPolynomialModule K ι A ≃ₗ[K]
      AdjoinRoot selected.annihilator ×
        DirectSum { i : decomposition.idx // i ≠ selected.selected }
          (fun j => K[X] ⧸ K[X] ∙ decomposition.prime j.1 ^ decomposition.exponent j.1) := by
  classical
  exact
    (rationalCanonicalSelectedRawAmbientSplit selected).restrictScalars K |>.trans <|
      LinearEquiv.prodCongr selected.quotientEquivAdjoinRoot
        (LinearEquiv.refl K
          (DirectSum { i : decomposition.idx // i ≠ selected.selected }
            (fun j =>
              K[X] ⧸ K[X] ∙ decomposition.prime j.1 ^ decomposition.exponent j.1)))

/-- The complementary PID summands after removing the selected cyclic summand. -/
abbrev RationalCanonicalSelectedTailModule
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    Type v :=
  DirectSum { i : decomposition.idx // i ≠ selected.selected }
    (fun j => K[X] ⧸ K[X] ∙ decomposition.prime j.1 ^ decomposition.exponent j.1)

/--
The raw tail component is invariant under the `X` action because the raw split
is `K[X]`-linear.
-/
theorem rationalCanonicalSelectedRawAmbientSplit_tail_X_smul
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition)
    (m : RationalCanonicalMatrixPolynomialModule K ι A) :
    (rationalCanonicalSelectedRawAmbientSplit selected ((Polynomial.X : K[X]) • m)).2 =
      ((Polynomial.X : K[X]) •
        ((rationalCanonicalSelectedRawAmbientSplit selected m).2 :
          RationalCanonicalSelectedTailModule selected)) := by
  classical
  simpa using congrArg Prod.snd
    ((rationalCanonicalSelectedRawAmbientSplit selected).map_smul (Polynomial.X : K[X]) m)

/--
The raw selected quotient component is invariant under the `X` action because
the raw split is `K[X]`-linear.
-/
theorem rationalCanonicalSelectedRawAmbientSplit_head_X_smul
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition)
    (m : RationalCanonicalMatrixPolynomialModule K ι A) :
    (rationalCanonicalSelectedRawAmbientSplit selected ((Polynomial.X : K[X]) • m)).1 =
      ((Polynomial.X : K[X]) •
        ((rationalCanonicalSelectedRawAmbientSplit selected m).1 :
          K[X] ⧸
            K[X] ∙ decomposition.prime selected.selected ^
              decomposition.exponent selected.selected)) := by
  classical
  simpa using congrArg Prod.fst
    ((rationalCanonicalSelectedRawAmbientSplit selected).map_smul (Polynomial.X : K[X]) m)

/--
The selected `AdjoinRoot` head component of the ambient split turns the `X`
action into multiplication by the selected root.
-/
theorem rationalCanonicalSelectedAmbientSplit_head_X_smul
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition)
    (m : RationalCanonicalMatrixPolynomialModule K ι A) :
    (rationalCanonicalSelectedAmbientSplit selected ((Polynomial.X : K[X]) • m)).1 =
      AdjoinRoot.root selected.annihilator *
        (rationalCanonicalSelectedAmbientSplit selected m).1 := by
  classical
  let raw := rationalCanonicalSelectedRawAmbientSplit selected
  let q := selected.quotientEquivAdjoinRoot
  have hraw :
      (raw ((Polynomial.X : K[X]) • m)).1 =
        (Polynomial.X : K[X]) • (raw m).1 :=
    rationalCanonicalSelectedRawAmbientSplit_head_X_smul selected m
  have hq :
      q ((Polynomial.X : K[X]) • (raw m).1) =
        AdjoinRoot.root selected.annihilator * q (raw m).1 :=
    selected.quotientEquivAdjoinRoot_X_smul (raw m).1
  change q (raw ((Polynomial.X : K[X]) • m)).1 =
    AdjoinRoot.root selected.annihilator * q (raw m).1
  rw [hraw]
  exact hq

/--
The tail component of the selected ambient split remains `K[X]`-linear for the
`X` action.
-/
theorem rationalCanonicalSelectedAmbientSplit_tail_X_smul
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition)
    (m : RationalCanonicalMatrixPolynomialModule K ι A) :
    (rationalCanonicalSelectedAmbientSplit selected ((Polynomial.X : K[X]) • m)).2 =
      ((Polynomial.X : K[X]) •
        ((rationalCanonicalSelectedAmbientSplit selected m).2 :
          RationalCanonicalSelectedTailModule selected)) := by
  classical
  let raw := rationalCanonicalSelectedRawAmbientSplit selected
  change (raw ((Polynomial.X : K[X]) • m)).2 =
    (Polynomial.X : K[X]) • (raw m).2
  exact rationalCanonicalSelectedRawAmbientSplit_tail_X_smul selected m

/-- The `K`-linear tail operator induced by multiplication by `X`. -/
noncomputable def rationalCanonicalSelectedTailXLinearMap
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    RationalCanonicalSelectedTailModule selected →ₗ[K]
      RationalCanonicalSelectedTailModule selected :=
  { toFun := fun y => (Polynomial.X : K[X]) • y
    map_add' := by
      intro x y
      exact smul_add (Polynomial.X : K[X]) x y
    map_smul' := by
      intro c y
      exact (smul_comm c (Polynomial.X : K[X]) y).symm }

/--
Pointwise head-coordinate form of the original matrix operator in selected/tail
split coordinates.
-/
theorem rationalCanonicalSelectedAmbientSplit_conj_toLin_head
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition)
    (x : AdjoinRoot selected.annihilator × RationalCanonicalSelectedTailModule selected) :
    (rationalCanonicalSelectedAmbientSplit selected
      (Module.AEval'.of (Matrix.toLin' A)
        ((Matrix.toLin' A)
          ((Module.AEval'.of (Matrix.toLin' A)).symm
            ((rationalCanonicalSelectedAmbientSplit selected).symm x))))).1 =
      AdjoinRoot.root selected.annihilator * x.1 := by
  classical
  let m : RationalCanonicalMatrixPolynomialModule K ι A :=
    (rationalCanonicalSelectedAmbientSplit selected).symm x
  have hm :
      Module.AEval'.of (Matrix.toLin' A)
          ((Matrix.toLin' A)
            ((Module.AEval'.of (Matrix.toLin' A)).symm m)) =
        (Polynomial.X : K[X]) • m := by
    rw [← Module.AEval'.X_smul_of]
    rw [LinearEquiv.apply_symm_apply]
  have hhead :=
    rationalCanonicalSelectedAmbientSplit_head_X_smul selected m
  rw [← hm] at hhead
  have hxsplit : rationalCanonicalSelectedAmbientSplit selected m = x := by
    exact LinearEquiv.apply_symm_apply
      (rationalCanonicalSelectedAmbientSplit selected) x
  rw [hxsplit] at hhead
  exact hhead

/--
Pointwise tail-coordinate form of the original matrix operator in selected/tail
split coordinates.
-/
theorem rationalCanonicalSelectedAmbientSplit_conj_toLin_tail
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition)
    (x : AdjoinRoot selected.annihilator × RationalCanonicalSelectedTailModule selected) :
    (rationalCanonicalSelectedAmbientSplit selected
      (Module.AEval'.of (Matrix.toLin' A)
        ((Matrix.toLin' A)
          ((Module.AEval'.of (Matrix.toLin' A)).symm
            ((rationalCanonicalSelectedAmbientSplit selected).symm x))))).2 =
      rationalCanonicalSelectedTailXLinearMap selected x.2 := by
  classical
  let m : RationalCanonicalMatrixPolynomialModule K ι A :=
    (rationalCanonicalSelectedAmbientSplit selected).symm x
  have hm :
      Module.AEval'.of (Matrix.toLin' A)
          ((Matrix.toLin' A)
            ((Module.AEval'.of (Matrix.toLin' A)).symm m)) =
        (Polynomial.X : K[X]) • m := by
    rw [← Module.AEval'.X_smul_of]
    rw [LinearEquiv.apply_symm_apply]
  have htail :=
    rationalCanonicalSelectedAmbientSplit_tail_X_smul selected m
  rw [← hm] at htail
  have hxsplit : rationalCanonicalSelectedAmbientSplit selected m = x := by
    exact LinearEquiv.apply_symm_apply
      (rationalCanonicalSelectedAmbientSplit selected) x
  rw [hxsplit] at htail
  simpa [rationalCanonicalSelectedTailXLinearMap] using htail

/--
The tail module is finite-dimensional over `K`: it is the second projection of
the selected ambient split of the finite canonical matrix module.
-/
noncomputable def rationalCanonicalSelectedTailModule_finite
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    Module.Finite K (RationalCanonicalSelectedTailModule selected) := by
  classical
  let split := rationalCanonicalSelectedAmbientSplit selected
  let proj :
      RationalCanonicalMatrixPolynomialModule K ι A →ₗ[K]
        RationalCanonicalSelectedTailModule selected :=
    (LinearMap.snd K (AdjoinRoot selected.annihilator)
      (RationalCanonicalSelectedTailModule selected)).comp split.toLinearMap
  have hsurj : Function.Surjective proj := by
    intro y
    refine ⟨split.symm (0, y), ?_⟩
    change (split (split.symm (0, y))).2 = y
    rw [LinearEquiv.apply_symm_apply]
  exact Module.Finite.of_surjective proj hsurj

/-- A canonical noncomputable basis of the complementary tail module. -/
noncomputable def rationalCanonicalSelectedTailBasis
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    Module.Basis
      (Module.Basis.ofVectorSpaceIndex K (RationalCanonicalSelectedTailModule selected))
      K (RationalCanonicalSelectedTailModule selected) :=
  Module.Basis.ofVectorSpace K (RationalCanonicalSelectedTailModule selected)

/--
The basis of the canonical matrix module obtained from the selected AdjoinRoot
power basis and an arbitrary vector-space basis of the complementary tail.
-/
noncomputable def rationalCanonicalSelectedAmbientBasis
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    Module.Basis
      (Fin selected.annihilator.natDegree ⊕
        Module.Basis.ofVectorSpaceIndex K (RationalCanonicalSelectedTailModule selected))
      K (RationalCanonicalMatrixPolynomialModule K ι A) := by
  classical
  let split := rationalCanonicalSelectedAmbientSplit selected
  let headBasis :
      Module.Basis (Fin selected.annihilator.natDegree) K
        (AdjoinRoot selected.annihilator) :=
    (AdjoinRoot.powerBasis' selected.annihilator_monic).basis
  let tailBasis :
      Module.Basis
        (Module.Basis.ofVectorSpaceIndex K (RationalCanonicalSelectedTailModule selected))
        K (RationalCanonicalSelectedTailModule selected) :=
    rationalCanonicalSelectedTailBasis selected
  exact (headBasis.prod tailBasis).map split.symm

/--
The same selected/tail basis transported from the canonical `K[X]`-module back
to the underlying vector space `ι → K`.
-/
noncomputable def rationalCanonicalSelectedVectorBasis
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    Module.Basis
      (Fin selected.annihilator.natDegree ⊕
        Module.Basis.ofVectorSpaceIndex K (RationalCanonicalSelectedTailModule selected))
      K (ι → K) :=
  (rationalCanonicalSelectedAmbientBasis selected).map
    (Module.AEval'.of (Matrix.toLin' A)).symm

/-- A finite-index basis of the complementary tail module. -/
noncomputable def rationalCanonicalSelectedTailFinBasis
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    Module.Basis (Fin (Module.finrank K (RationalCanonicalSelectedTailModule selected)))
      K (RationalCanonicalSelectedTailModule selected) := by
  classical
  exact @Module.finBasis K (RationalCanonicalSelectedTailModule selected)
    _ _ _ (Module.Free.of_basis (rationalCanonicalSelectedTailBasis selected)) _
    (rationalCanonicalSelectedTailModule_finite selected)

/--
Fin-indexed version of the selected/tail basis on the underlying vector space.
This index shape is closer to the eventual block-step matrix data.
-/
noncomputable def rationalCanonicalSelectedVectorFinBasis
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    Module.Basis
      (Fin selected.annihilator.natDegree ⊕
        Fin (Module.finrank K (RationalCanonicalSelectedTailModule selected)))
      K (ι → K) := by
  classical
  let split := rationalCanonicalSelectedAmbientSplit selected
  let headBasis :
      Module.Basis (Fin selected.annihilator.natDegree) K
        (AdjoinRoot selected.annihilator) :=
    (AdjoinRoot.powerBasis' selected.annihilator_monic).basis
  let tailBasis := rationalCanonicalSelectedTailFinBasis selected
  exact (headBasis.prod tailBasis).map
    (split.symm.trans (Module.AEval'.of (Matrix.toLin' A)).symm)

/-- Definitional form of the Fin-indexed selected/tail vector basis. -/
theorem rationalCanonicalSelectedVectorFinBasis_eq_prod_map
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    rationalCanonicalSelectedVectorFinBasis selected =
      (((AdjoinRoot.powerBasis' selected.annihilator_monic).basis).prod
        (rationalCanonicalSelectedTailFinBasis selected)).map
          ((rationalCanonicalSelectedAmbientSplit selected).symm.trans
            (Module.AEval'.of (Matrix.toLin' A)).symm) :=
  rfl

/--
Columns of the selected/tail vector-space basis in the standard function basis.
This is the rectangular basis matrix before choosing an ambient index
equivalence to turn it into the square change-of-basis matrix `P`.
-/
noncomputable def rationalCanonicalSelectedBasisMatrix
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    Matrix ι
      (Fin selected.annihilator.natDegree ⊕
        Fin (Module.finrank K (RationalCanonicalSelectedTailModule selected))) K :=
  (Pi.basisFun K ι).toMatrix (rationalCanonicalSelectedVectorFinBasis selected)

/--
The selected companion block indices plus the Fin-indexed tail basis have the
same cardinality as the ambient matrix index.
-/
theorem rationalCanonicalSelectedVectorFinBasis_card_eq
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    Fintype.card
      (Fin selected.annihilator.natDegree ⊕
        Fin (Module.finrank K (RationalCanonicalSelectedTailModule selected))) =
      Fintype.card ι := by
  classical
  have hb := Module.finrank_eq_card_basis (rationalCanonicalSelectedVectorFinBasis selected)
  have hfun : Module.finrank K (ι → K) = Fintype.card ι :=
    Module.finrank_fintype_fun_eq_card K
  exact hb.symm.trans hfun

/-- A noncomputable index equivalence from the selected/tail basis index to `ι`. -/
noncomputable def rationalCanonicalSelectedIndexEquiv
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    (Fin selected.annihilator.natDegree ⊕
      Fin (Module.finrank K (RationalCanonicalSelectedTailModule selected))) ≃ ι :=
  Fintype.equivOfCardEq (rationalCanonicalSelectedVectorFinBasis_card_eq selected)

/-- The selected/tail vector-space basis reindexed by the ambient matrix index. -/
noncomputable def rationalCanonicalSelectedReindexedBasis
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    Module.Basis ι K (ι → K) :=
  (rationalCanonicalSelectedVectorFinBasis selected).reindex
    (rationalCanonicalSelectedIndexEquiv selected)

/--
The matrix of selected and tail basis vectors in standard coordinates,
with columns reindexed by the ambient matrix index.
-/
noncomputable def rationalCanonicalSelectedSquareBasisMatrix
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    Matrix ι ι K :=
  (Pi.basisFun K ι).toMatrix (rationalCanonicalSelectedReindexedBasis selected)

/--
The matrix whose columns express the standard basis vectors in the reindexed
basis of the selected summand and its complementary tail.
-/
noncomputable def rationalCanonicalSelectedSquareBasisMatrixInv
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    Matrix ι ι K :=
  (rationalCanonicalSelectedReindexedBasis selected).toMatrix (Pi.basisFun K ι)

/-- The selected square basis matrix is invertible. -/
theorem rationalCanonicalSelectedSquareBasisMatrix_inverse
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    HasMatrixInverse
      (rationalCanonicalSelectedSquareBasisMatrix selected)
      (rationalCanonicalSelectedSquareBasisMatrixInv selected) := by
  classical
  let bStd := Pi.basisFun K ι
  let bSel := rationalCanonicalSelectedReindexedBasis selected
  change HasMatrixInverse (bStd.toMatrix bSel) (bSel.toMatrix bStd)
  constructor
  · simpa using (Module.Basis.toMatrix_mul_toMatrix bSel bStd bSel)
  · simpa using (Module.Basis.toMatrix_mul_toMatrix bStd bSel bStd)

/--
Matrix of `Matrix.toLin' A` in the selected/tail basis.  The following theorem
identifies this matrix with the explicit similarity `Pinv * A * P`.
-/
noncomputable def rationalCanonicalSelectedBasisLinearMapMatrix
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    Matrix ι ι K :=
  LinearMap.toMatrix
    (rationalCanonicalSelectedReindexedBasis selected)
    (rationalCanonicalSelectedReindexedBasis selected)
    (Matrix.toLin' A)

/--
The selected-basis matrix is exactly the explicit similarity transform built
from the square basis matrix and its inverse.
-/
theorem rationalCanonicalSelectedBasisLinearMapMatrix_eq_similarity
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    rationalCanonicalSelectedBasisLinearMapMatrix selected =
      rationalCanonicalSelectedSquareBasisMatrixInv selected * A *
        rationalCanonicalSelectedSquareBasisMatrix selected := by
  classical
  let bStd := Pi.basisFun K ι
  let bSel := rationalCanonicalSelectedReindexedBasis selected
  change LinearMap.toMatrix bSel bSel (Matrix.toLin' A) =
    bSel.toMatrix bStd * A * bStd.toMatrix bSel
  have hstd : LinearMap.toMatrix bStd bStd (Matrix.toLin' A) = A := by
    rw [← Matrix.toLin_eq_toLin']
    exact LinearMap.toMatrix_toLin bStd bStd A
  have h := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
    (b := bSel) (b' := bStd) (c := bSel) (c' := bStd) (f := Matrix.toLin' A)
  rw [hstd] at h
  exact h.symm

/--
Split equivalence from the ambient matrix index to the selected companion-block
indices followed by the Fin-indexed tail basis.
-/
noncomputable def rationalCanonicalSelectedSplitIndex
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    ι ≃ (Fin selected.annihilator.natDegree) ⊕ₗ
      (Fin (Module.finrank K (RationalCanonicalSelectedTailModule selected))) :=
  (rationalCanonicalSelectedIndexEquiv selected).symm.trans
    (sumToLexEquiv (Fin selected.annihilator.natDegree)
      (Fin (Module.finrank K (RationalCanonicalSelectedTailModule selected))))

/--
The matrix of the original operator in the selected and tail basis, with
indices in the lexicographic sum of the head and tail index types.
-/
noncomputable def rationalCanonicalSelectedSplitLinearMapMatrix
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    Matrix
      ((Fin selected.annihilator.natDegree) ⊕ₗ
        (Fin (Module.finrank K (RationalCanonicalSelectedTailModule selected))))
      ((Fin selected.annihilator.natDegree) ⊕ₗ
        (Fin (Module.finrank K (RationalCanonicalSelectedTailModule selected)))) K :=
  Matrix.reindex (rationalCanonicalSelectedSplitIndex selected)
    (rationalCanonicalSelectedSplitIndex selected)
    (rationalCanonicalSelectedBasisLinearMapMatrix selected)

/--
The selected split matrix is the matrix of `Matrix.toLin' A` in the Fin-indexed
selected/tail basis, reindexed from the raw sum to the lexicographic sum.
-/
theorem rationalCanonicalSelectedSplitLinearMapMatrix_eq_vectorFinBasis
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    rationalCanonicalSelectedSplitLinearMapMatrix selected =
      Matrix.reindex
        (sumToLexEquiv
          (Fin selected.annihilator.natDegree)
          (Fin (Module.finrank K (RationalCanonicalSelectedTailModule selected))))
        (sumToLexEquiv
          (Fin selected.annihilator.natDegree)
          (Fin (Module.finrank K (RationalCanonicalSelectedTailModule selected))))
        (LinearMap.toMatrix
          (rationalCanonicalSelectedVectorFinBasis selected)
          (rationalCanonicalSelectedVectorFinBasis selected)
          (Matrix.toLin' A)) := by
  classical
  let β :=
    (Fin selected.annihilator.natDegree) ⊕
      Fin (Module.finrank K (RationalCanonicalSelectedTailModule selected))
  let b : Module.Basis β K (ι → K) :=
    rationalCanonicalSelectedVectorFinBasis selected
  let e : β ≃ ι :=
    rationalCanonicalSelectedIndexEquiv selected
  let s :
      β ≃
        (Fin selected.annihilator.natDegree) ⊕ₗ
          Fin (Module.finrank K (RationalCanonicalSelectedTailModule selected)) :=
    sumToLexEquiv
      (Fin selected.annihilator.natDegree)
      (Fin (Module.finrank K (RationalCanonicalSelectedTailModule selected)))
  ext i j
  simp [rationalCanonicalSelectedSplitLinearMapMatrix,
    rationalCanonicalSelectedBasisLinearMapMatrix,
    rationalCanonicalSelectedReindexedBasis,
    rationalCanonicalSelectedSplitIndex,
    Matrix.reindex_apply, LinearMap.toMatrix_apply,
    Module.Basis.reindex_apply]

/--
In selected/tail product coordinates, the original matrix operator is
conjugate to root multiplication on the selected `AdjoinRoot` factor and the
`X` action on the tail.
-/
theorem rationalCanonicalSelectedVectorFinBasis_conj_toLin
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition)
    (x : AdjoinRoot selected.annihilator × RationalCanonicalSelectedTailModule selected) :
    ((rationalCanonicalSelectedAmbientSplit selected).symm.trans
        (Module.AEval'.of (Matrix.toLin' A)).symm).symm
      ((Matrix.toLin' A)
        (((rationalCanonicalSelectedAmbientSplit selected).symm.trans
            (Module.AEval'.of (Matrix.toLin' A)).symm) x)) =
      (AdjoinRoot.root selected.annihilator * x.1,
        rationalCanonicalSelectedTailXLinearMap selected x.2) := by
  classical
  let split := rationalCanonicalSelectedAmbientSplit selected
  let e := Module.AEval'.of (Matrix.toLin' A)
  apply Prod.ext
  · change
      (split
        (e
          ((Matrix.toLin' A)
            (e.symm (split.symm x))))).1 =
        AdjoinRoot.root selected.annihilator * x.1
    simpa [split, e] using
      rationalCanonicalSelectedAmbientSplit_conj_toLin_head selected x
  · change
      (split
        (e
          ((Matrix.toLin' A)
            (e.symm (split.symm x))))).2 =
        rationalCanonicalSelectedTailXLinearMap selected x.2
    simpa [split, e] using
      rationalCanonicalSelectedAmbientSplit_conj_toLin_tail selected x

/-- The selected head-head block is root multiplication in the power basis. -/
theorem rationalCanonicalSelectedVectorFinBasis_head_head
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition)
    (i j : Fin selected.annihilator.natDegree) :
    (LinearMap.toMatrix
      (rationalCanonicalSelectedVectorFinBasis selected)
      (rationalCanonicalSelectedVectorFinBasis selected)
      (Matrix.toLin' A)) (Sum.inl i) (Sum.inl j) =
      ((Algebra.leftMulMatrix
          (AdjoinRoot.powerBasis' selected.annihilator_monic).basis)
        (AdjoinRoot.powerBasis' selected.annihilator_monic).gen) i j := by
  classical
  let split := rationalCanonicalSelectedAmbientSplit selected
  let e := Module.AEval'.of (Matrix.toLin' A)
  let headBasis :
      Module.Basis (Fin selected.annihilator.natDegree) K
        (AdjoinRoot selected.annihilator) :=
    (AdjoinRoot.powerBasis' selected.annihilator_monic).basis
  let tailBasis := rationalCanonicalSelectedTailFinBasis selected
  let prodBasis := headBasis.prod tailBasis
  let F :
      (AdjoinRoot selected.annihilator × RationalCanonicalSelectedTailModule selected)
        ≃ₗ[K] (ι → K) :=
    split.symm.trans e.symm
  have hb :
      rationalCanonicalSelectedVectorFinBasis selected = prodBasis.map F := by
    rfl
  rw [hb]
  rw [LinearMap.toMatrix_apply]
  refine Eq.trans ?_ (Algebra.leftMulMatrix_eq_repr_mul headBasis
    (AdjoinRoot.powerBasis' selected.annihilator_monic).gen i j).symm
  simp only [Module.Basis.map_apply]
  change
    (prodBasis.repr
      (F.symm ((Matrix.toLin' A) (F (prodBasis (Sum.inl j)))))) (Sum.inl i) =
    (headBasis.repr
      ((AdjoinRoot.powerBasis' selected.annihilator_monic).gen * headBasis j)) i
  have hFsymm :
      F.symm ((Matrix.toLin' A) (F (prodBasis (Sum.inl j)))) =
        (AdjoinRoot.root selected.annihilator * (prodBasis (Sum.inl j)).1,
          rationalCanonicalSelectedTailXLinearMap selected
            (prodBasis (Sum.inl j)).2) := by
    simpa [F, split, e] using
      rationalCanonicalSelectedVectorFinBasis_conj_toLin selected
        (prodBasis (Sum.inl j))
  rw [hFsymm]
  rw [Module.Basis.prod_repr_inl]
  rw [Module.Basis.prod_apply_inl_fst]
  rfl

/-- The head coordinate of the image of a tail basis vector is zero. -/
theorem rationalCanonicalSelectedVectorFinBasis_head_tail_zero
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition)
    (i : Fin selected.annihilator.natDegree)
    (j : Fin (Module.finrank K (RationalCanonicalSelectedTailModule selected))) :
    (LinearMap.toMatrix
      (rationalCanonicalSelectedVectorFinBasis selected)
      (rationalCanonicalSelectedVectorFinBasis selected)
      (Matrix.toLin' A)) (Sum.inl i) (Sum.inr j) = 0 := by
  classical
  let split := rationalCanonicalSelectedAmbientSplit selected
  let e := Module.AEval'.of (Matrix.toLin' A)
  let headBasis :
      Module.Basis (Fin selected.annihilator.natDegree) K
        (AdjoinRoot selected.annihilator) :=
    (AdjoinRoot.powerBasis' selected.annihilator_monic).basis
  let tailBasis := rationalCanonicalSelectedTailFinBasis selected
  let prodBasis := headBasis.prod tailBasis
  let F :
      (AdjoinRoot selected.annihilator × RationalCanonicalSelectedTailModule selected)
        ≃ₗ[K] (ι → K) :=
    split.symm.trans e.symm
  have hb :
      rationalCanonicalSelectedVectorFinBasis selected = prodBasis.map F := by
    rfl
  rw [hb]
  rw [LinearMap.toMatrix_apply]
  simp only [Module.Basis.map_apply]
  change
    (prodBasis.repr
      (F.symm ((Matrix.toLin' A) (F (prodBasis (Sum.inr j)))))) (Sum.inl i) = 0
  have hFsymm :
      F.symm ((Matrix.toLin' A) (F (prodBasis (Sum.inr j)))) =
        (AdjoinRoot.root selected.annihilator * (prodBasis (Sum.inr j)).1,
          rationalCanonicalSelectedTailXLinearMap selected
            (prodBasis (Sum.inr j)).2) := by
    simpa [F, split, e] using
      rationalCanonicalSelectedVectorFinBasis_conj_toLin selected
        (prodBasis (Sum.inr j))
  rw [hFsymm]
  rw [Module.Basis.prod_repr_inl]
  rw [Module.Basis.prod_apply_inr_fst]
  simp

/-- The tail coordinate of the image of a head basis vector is zero. -/
theorem rationalCanonicalSelectedVectorFinBasis_tail_head_zero
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition)
    (i : Fin (Module.finrank K (RationalCanonicalSelectedTailModule selected)))
    (j : Fin selected.annihilator.natDegree) :
    (LinearMap.toMatrix
      (rationalCanonicalSelectedVectorFinBasis selected)
      (rationalCanonicalSelectedVectorFinBasis selected)
      (Matrix.toLin' A)) (Sum.inr i) (Sum.inl j) = 0 := by
  classical
  let split := rationalCanonicalSelectedAmbientSplit selected
  let e := Module.AEval'.of (Matrix.toLin' A)
  let headBasis :
      Module.Basis (Fin selected.annihilator.natDegree) K
        (AdjoinRoot selected.annihilator) :=
    (AdjoinRoot.powerBasis' selected.annihilator_monic).basis
  let tailBasis := rationalCanonicalSelectedTailFinBasis selected
  let prodBasis := headBasis.prod tailBasis
  let F :
      (AdjoinRoot selected.annihilator × RationalCanonicalSelectedTailModule selected)
        ≃ₗ[K] (ι → K) :=
    split.symm.trans e.symm
  have hb :
      rationalCanonicalSelectedVectorFinBasis selected = prodBasis.map F := by
    rfl
  rw [hb]
  rw [LinearMap.toMatrix_apply]
  simp only [Module.Basis.map_apply]
  change
    (prodBasis.repr
      (F.symm ((Matrix.toLin' A) (F (prodBasis (Sum.inl j)))))) (Sum.inr i) = 0
  have hFsymm :
      F.symm ((Matrix.toLin' A) (F (prodBasis (Sum.inl j)))) =
        (AdjoinRoot.root selected.annihilator * (prodBasis (Sum.inl j)).1,
          rationalCanonicalSelectedTailXLinearMap selected
            (prodBasis (Sum.inl j)).2) := by
    simpa [F, split, e] using
      rationalCanonicalSelectedVectorFinBasis_conj_toLin selected
        (prodBasis (Sum.inl j))
  rw [hFsymm]
  rw [Module.Basis.prod_repr_inr]
  rw [Module.Basis.prod_apply_inl_snd]
  simp [rationalCanonicalSelectedTailXLinearMap]

/-- Head block of the selected/tail split matrix. -/
noncomputable def rationalCanonicalSelectedSplitHead
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
  Matrix (Fin selected.annihilator.natDegree)
    (Fin selected.annihilator.natDegree) K :=
  (rationalCanonicalSelectedSplitLinearMapMatrix selected).toBlocks₁₁

/-- Tail block of the selected/tail split matrix. -/
noncomputable def rationalCanonicalSelectedSplitTail
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    Matrix (Fin (Module.finrank K (RationalCanonicalSelectedTailModule selected)))
      (Fin (Module.finrank K (RationalCanonicalSelectedTailModule selected))) K :=
  (rationalCanonicalSelectedSplitLinearMapMatrix selected).toBlocks₂₂

/--
The selected split matrix equals the block diagonal matrix of its head and
tail diagonal blocks.
-/
def RationalCanonicalSelectedSplitBlockEquation
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) : Prop :=
  rationalCanonicalSelectedSplitLinearMapMatrix selected =
    rationalCanonicalBlockDiagLex
      (rationalCanonicalSelectedSplitHead selected)
      (rationalCanonicalSelectedSplitTail selected)

/--
The selected head has companion form for the chosen annihilator, and the
selected split matrix is block diagonal with the selected head and tail.
-/
structure RationalCanonicalSelectedBlockStepCertificate
    (K : Type v) (ι : Type u) [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K)
    (decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A)
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) where
  head_companion :
    SingleCompanionBlockForm
      (rationalCanonicalSelectedSplitHead selected)
      selected.annihilator
  block_eq :
    RationalCanonicalSelectedSplitBlockEquation selected

/-- Both off-diagonal blocks of the selected split matrix vanish. -/
structure RationalCanonicalSelectedSplitBlockCertificate
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) where
  toBlocks₁₂_zero :
    (rationalCanonicalSelectedSplitLinearMapMatrix selected).toBlocks₁₂ = 0
  toBlocks₂₁_zero :
    (rationalCanonicalSelectedSplitLinearMapMatrix selected).toBlocks₂₁ = 0

/-- Off-diagonal zero blocks imply the selected/tail block-diagonal equation. -/
theorem rationalCanonicalSelectedSplitBlockEquation_of_certificate
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    {selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition}
    (certificate : RationalCanonicalSelectedSplitBlockCertificate selected) :
    RationalCanonicalSelectedSplitBlockEquation selected := by
  classical
  let M := rationalCanonicalSelectedSplitLinearMapMatrix selected
  change M =
    rationalCanonicalBlockDiagLex M.toBlocks₁₁ M.toBlocks₂₂
  rw [← Matrix.fromBlocks_toBlocks M]
  rw [certificate.toBlocks₁₂_zero, certificate.toBlocks₂₁_zero]
  ext i j <;> cases i <;> cases j <;>
    simp [rationalCanonicalBlockDiagLex, sumToLexEquiv, Matrix.reindex_apply,
      Matrix.submatrix_apply, Function.comp_def] <;> rfl

/--
The selected head block is the matrix of multiplication by the adjoined root
in the standard power basis of the annihilator quotient.
-/
def RationalCanonicalSelectedHeadCompanionCertificate
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) : Prop :=
  rationalCanonicalSelectedSplitHead selected =
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' selected.annihilator_monic).basis)
      (AdjoinRoot.powerBasis' selected.annihilator_monic).gen

/-- Root multiplication in the power basis gives the selected head companion form. -/
theorem rationalCanonicalSelected_head_companion_of_certificate
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    {selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition}
    (certificate : RationalCanonicalSelectedHeadCompanionCertificate selected) :
    SingleCompanionBlockForm
      (rationalCanonicalSelectedSplitHead selected)
      selected.annihilator := by
  rw [certificate]
  exact singleCompanionBlockForm_adjoinRoot_leftMulMatrix_powerBasis
    selected.annihilator selected.annihilator_monic
    selected.annihilator_natDegree_pos

/-- The selected split head is exactly multiplication by the AdjoinRoot root. -/
theorem rationalCanonicalSelectedHeadCompanionCertificate_concrete
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    RationalCanonicalSelectedHeadCompanionCertificate selected := by
  classical
  ext i j
  have hmatrix :=
    rationalCanonicalSelectedSplitLinearMapMatrix_eq_vectorFinBasis selected
  have hentry := congrFun (congrFun hmatrix (Sum.inl i)) (Sum.inl j)
  simpa [RationalCanonicalSelectedHeadCompanionCertificate,
    rationalCanonicalSelectedSplitHead, Matrix.toBlocks₁₁, Matrix.reindex_apply]
    using hentry.trans
      (rationalCanonicalSelectedVectorFinBasis_head_head selected i j)

/-- The selected/tail split matrix has zero off-diagonal blocks. -/
noncomputable def rationalCanonicalSelectedSplitBlockCertificate_concrete
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    RationalCanonicalSelectedSplitBlockCertificate selected := by
  classical
  constructor
  · ext i j
    have hmatrix :=
      rationalCanonicalSelectedSplitLinearMapMatrix_eq_vectorFinBasis selected
    have hentry := congrFun (congrFun hmatrix (Sum.inl i)) (Sum.inr j)
    simpa [Matrix.toBlocks₁₂, Matrix.reindex_apply]
      using hentry.trans
        (rationalCanonicalSelectedVectorFinBasis_head_tail_zero selected i j)
  · ext i j
    have hmatrix :=
      rationalCanonicalSelectedSplitLinearMapMatrix_eq_vectorFinBasis selected
    have hentry := congrFun (congrFun hmatrix (Sum.inr i)) (Sum.inl j)
    simpa [Matrix.toBlocks₂₁, Matrix.reindex_apply]
      using hentry.trans
        (rationalCanonicalSelectedVectorFinBasis_tail_head_zero selected i j)

/--
The selected head is root multiplication in the power basis, and both
off-diagonal blocks of the selected split vanish.
-/
structure RationalCanonicalSelectedAlgebraicBlockCertificate
    (K : Type v) (ι : Type u) [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K)
    (decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A)
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) where
  head :
    RationalCanonicalSelectedHeadCompanionCertificate selected
  split :
    RationalCanonicalSelectedSplitBlockCertificate selected

/--
In the basis of the selected PID summand and its complement, the head
represents root multiplication and the off-diagonal blocks vanish.
-/
noncomputable def rationalCanonicalSelectedAlgebraicBlockCertificate
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    RationalCanonicalSelectedAlgebraicBlockCertificate K ι A decomposition selected where
  head := rationalCanonicalSelectedHeadCompanionCertificate_concrete selected
  split := rationalCanonicalSelectedSplitBlockCertificate_concrete selected

/--
Root multiplication in the head and vanishing off-diagonal blocks give a
companion head and the block-diagonal equation, respectively.
-/
def rationalCanonicalSelectedBlockStepCertificateOfAlgebraicCertificate
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    {selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition}
    (certificate :
      RationalCanonicalSelectedAlgebraicBlockCertificate K ι A decomposition selected) :
    RationalCanonicalSelectedBlockStepCertificate K ι A decomposition selected where
  head_companion :=
    rationalCanonicalSelected_head_companion_of_certificate certificate.head
  block_eq :=
    rationalCanonicalSelectedSplitBlockEquation_of_certificate certificate.split

/--
In a positive-dimensional matrix module, the PID decomposition must contain a
summand with positive exponent.
-/
theorem rationalCanonicalDecomposition_exists_positive_exponent
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι K)
    (decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A) :
    ∃ i, 0 < decomposition.exponent i := by
  classical
  by_contra hnone
  have hall_zero : ∀ i, decomposition.exponent i = 0 := by
    intro i
    exact Nat.eq_zero_of_not_pos (by
      intro hpos
      exact hnone ⟨i, hpos⟩)
  have hsub_each :
      ∀ i, Subsingleton
        (K[X] ⧸ K[X] ∙ decomposition.prime i ^ decomposition.exponent i) :=
    quotients_subsingleton_of_exponents_zero
      decomposition hall_zero
  have hds : Subsingleton
      (DirectSum decomposition.idx
        (fun i => K[X] ⧸ K[X] ∙ decomposition.prime i ^ decomposition.exponent i)) :=
    @Unique.instSubsingleton _ (@DirectSum.unique _ _ _ hsub_each)
  rcases decomposition.decomposition with ⟨e⟩
  have hMsub : Subsingleton (RationalCanonicalMatrixPolynomialModule K ι A) :=
    @Equiv.subsingleton _ _ e.toEquiv hds
  have hnontriv := rationalCanonicalMatrixPolynomialModule_nontrivial_of_nonempty A
  exact (not_subsingleton_iff_nontrivial.mpr hnontriv) hMsub

/--
Choose a positive-exponent summand in a PID decomposition of the matrix
module when the matrix index type is nonempty.
-/
noncomputable def rationalCanonicalEffectiveSummandIndexOfDecomposition
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι K}
    (decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A) :
    RationalCanonicalEffectiveSummandIndex K ι A decomposition := by
  classical
  let h := rationalCanonicalDecomposition_exists_positive_exponent A decomposition
  exact ⟨Classical.choose h, Classical.choose_spec h⟩

/--
For each nonempty matrix index and supplied PID decomposition, choose a
summand with positive exponent.
-/
noncomputable def rationalCanonicalEffectiveSummandIndexBridge
    (K : Type v) [Field K] :
    RationalCanonicalEffectiveSummandIndexBridge.{u, v} K where
  choose := fun _A _data decomposition =>
    rationalCanonicalEffectiveSummandIndexOfDecomposition decomposition

/--
Normalize the irreducible factor at the given positive-exponent index and
identify its cyclic quotient with the quotient by the normalized power.
-/
noncomputable def rationalCanonicalSelectedCyclicSummandOfIndex
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    (decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A)
    (selected : decomposition.idx)
    (exponent_pos : 0 < decomposition.exponent selected) :
    RationalCanonicalSelectedCyclicSummand K ι A decomposition := by
  classical
  let p : K[X] := decomposition.prime selected
  let q : K[X] := normalize p
  have hp_irred : Irreducible p := decomposition.prime_irreducible selected
  have hp_ne_zero : p ≠ 0 := hp_irred.ne_zero
  have hq_monic : q.Monic := by
    simpa [q, p] using Polynomial.monic_normalize hp_ne_zero
  have hq_assoc : Associated q p := by
    rw [← normalize_eq_normalize_iff_associated]
    simp [q, p, normalize_idem]
  let annihilator : K[X] := q ^ decomposition.exponent selected
  have hann_monic : annihilator.Monic := by
    simpa [annihilator] using hq_monic.pow (decomposition.exponent selected)
  have hq_natDegree_pos : 0 < q.natDegree := by
    exact (hq_assoc.irreducible_iff.mpr hp_irred).natDegree_pos
  have hann_natDegree_pos : 0 < annihilator.natDegree := by
    change 0 < (q ^ decomposition.exponent selected).natDegree
    rw [hq_monic.natDegree_pow]
    exact Nat.mul_pos exponent_pos hq_natDegree_pos
  exact
    { selected := selected
      exponent_pos := exponent_pos
      cyclic_factor := q
      cyclic_factor_monic := hq_monic
      cyclic_factor_associated := hq_assoc
      annihilator := annihilator
      annihilator_eq := rfl
      annihilator_monic := hann_monic
      annihilator_natDegree_pos := hann_natDegree_pos
      quotient_equiv :=
        quotient_span_singleton_pow_equiv_of_associated hq_assoc
          (decomposition.exponent selected) }

/--
A positive-exponent index selection gives a cyclic summand with monic
annihilator by normalizing the factor at the selected index.
-/
noncomputable def rationalCanonicalSelectedCyclicSummandBridgeOfEffectiveIndexBridge
    {K : Type v} [Field K]
    (bridge : RationalCanonicalEffectiveSummandIndexBridge.{u, v} K) :
    RationalCanonicalSelectedCyclicSummandBridge.{u, v} K where
  select := fun A data decomposition =>
    let chosen := bridge.choose A data decomposition
    rationalCanonicalSelectedCyclicSummandOfIndex
      decomposition chosen.selected chosen.exponent_pos

/--
A similarity and reindexing exhibiting a block diagonal matrix with a companion
head and complementary tail. The head has positive size equal to the degree
of its monic annihilator.
-/
structure RationalCanonicalCyclicBlockStepData
    (K : Type v) (ι : Type u) [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) where
  headBlock : SquareUniverse.{v, u} K
  tailBlock : SquareUniverse.{v, u} K
  P : Matrix ι ι K
  Pinv : Matrix ι ι K
  inverse_P : HasMatrixInverse P Pinv
  cyclic_annihilator : K[X]
  cyclic_annihilator_monic : cyclic_annihilator.Monic
  cyclic_blockSize : Nat
  cyclic_blockSize_pos : 0 < cyclic_blockSize
  cyclic_blockSize_eq_natDegree : cyclic_blockSize = cyclic_annihilator.natDegree
  block_card_eq : Fintype.card headBlock.ι = cyclic_blockSize
  head_companion : SingleCompanionBlockForm headBlock.A cyclic_annihilator
  splitIndex : ι ≃ headBlock.ι ⊕ₗ tailBlock.ι
  block_eq :
    Matrix.reindex splitIndex splitIndex (Pinv * A * P) =
      rationalCanonicalBlockDiagLex headBlock.A tailBlock.A

namespace RationalCanonicalCyclicBlockStepData

variable {K : Type v} {ι : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] {A : Matrix ι ι K}
variable (data : RationalCanonicalCyclicBlockStepData K ι A)

/-- The index type of the head block. -/
abbrev blockIdx : Type u := data.headBlock.ι

/-- The matrix of the head block. -/
abbrev head : Matrix data.blockIdx data.blockIdx K := data.headBlock.A

/-- The stored finite enumeration of the head index. -/
abbrev fintype_blockIdx : Fintype data.blockIdx := data.headBlock.fintype_ι

/-- The stored equality decision procedure for the head index. -/
abbrev decEq_blockIdx : DecidableEq data.blockIdx := data.headBlock.decEq_ι

/-- The stored linear order on the head index. -/
abbrev linearOrder_blockIdx : LinearOrder data.blockIdx := data.headBlock.linOrder_ι

/-- The index type of the tail block. -/
abbrev tailIdx : Type u := data.tailBlock.ι

/-- The matrix of the tail block. -/
abbrev tail : Matrix data.tailIdx data.tailIdx K := data.tailBlock.A

/-- The stored finite enumeration of the tail index. -/
abbrev fintype_tailIdx : Fintype data.tailIdx := data.tailBlock.fintype_ι

/-- The stored equality decision procedure for the tail index. -/
abbrev decEq_tailIdx : DecidableEq data.tailIdx := data.tailBlock.decEq_ι

/-- The stored linear order on the tail index. -/
abbrev linearOrder_tailIdx : LinearOrder data.tailIdx := data.tailBlock.linOrder_ι

end RationalCanonicalCyclicBlockStepData

/--
The selected and tail basis gives a similarity whose blocks are the companion
head and complementary tail, with both block index types lifted to the
ambient universe.
-/
noncomputable def rationalCanonicalCyclicBlockStepDataOfSelectedCertificate
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    {selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition}
    (certificate :
      RationalCanonicalSelectedBlockStepCertificate K ι A decomposition selected) :
    RationalCanonicalCyclicBlockStepData K ι A := by
  let liftSplit :
      (Fin selected.annihilator.natDegree) ⊕ₗ
          (Fin (Module.finrank K (RationalCanonicalSelectedTailModule selected))) ≃
        (ULift.{u, 0} (Fin selected.annihilator.natDegree)) ⊕ₗ
          (ULift.{u, 0}
            (Fin (Module.finrank K (RationalCanonicalSelectedTailModule selected)))) :=
    (sumToLexEquiv
        (Fin selected.annihilator.natDegree)
        (Fin (Module.finrank K (RationalCanonicalSelectedTailModule selected)))).symm.trans <|
      (Equiv.sumCongr Equiv.ulift.symm Equiv.ulift.symm).trans <|
        sumToLexEquiv
          (ULift.{u, 0} (Fin selected.annihilator.natDegree))
          (ULift.{u, 0}
            (Fin (Module.finrank K (RationalCanonicalSelectedTailModule selected))))
  exact {
  headBlock := SquareUniverse.ofMatrixWith
    (ι := ULift.{u, 0} (Fin selected.annihilator.natDegree))
    inferInstance inferInstance inferInstance
    (Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm
      (rationalCanonicalSelectedSplitHead selected))
  tailBlock := SquareUniverse.ofMatrixWith
    (ι := ULift.{u, 0} (Fin (Module.finrank K (RationalCanonicalSelectedTailModule selected))))
    inferInstance inferInstance inferInstance
    (Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm
      (rationalCanonicalSelectedSplitTail selected))
  P := rationalCanonicalSelectedSquareBasisMatrix selected
  Pinv := rationalCanonicalSelectedSquareBasisMatrixInv selected
  inverse_P := rationalCanonicalSelectedSquareBasisMatrix_inverse selected
  cyclic_annihilator := selected.annihilator
  cyclic_annihilator_monic := selected.annihilator_monic
  cyclic_blockSize := selected.annihilator.natDegree
  cyclic_blockSize_pos := selected.annihilator_natDegree_pos
  cyclic_blockSize_eq_natDegree := rfl
  block_card_eq :=
    (Fintype.card_ulift (Fin selected.annihilator.natDegree)).trans (Fintype.card_fin _)
  head_companion :=
    singleCompanionBlockForm_reindex Equiv.ulift.symm certificate.head_companion
  splitIndex :=
    (rationalCanonicalSelectedSplitIndex selected).trans liftSplit
  block_eq := by
    have hsim := rationalCanonicalSelectedBasisLinearMapMatrix_eq_similarity selected
    have hcombine :
        Matrix.reindex
            ((rationalCanonicalSelectedSplitIndex selected).trans liftSplit)
            ((rationalCanonicalSelectedSplitIndex selected).trans liftSplit)
            (rationalCanonicalSelectedBasisLinearMapMatrix selected) =
          Matrix.reindex liftSplit liftSplit
            (rationalCanonicalSelectedSplitLinearMapMatrix selected) := by
      rw [← reindex_reindex
        (rationalCanonicalSelectedSplitIndex selected)
        (rationalCanonicalSelectedSplitIndex selected)
        liftSplit liftSplit
        (rationalCanonicalSelectedBasisLinearMapMatrix selected)]
      rfl
    change
      Matrix.reindex
          ((rationalCanonicalSelectedSplitIndex selected).trans liftSplit)
          ((rationalCanonicalSelectedSplitIndex selected).trans liftSplit)
          (rationalCanonicalSelectedSquareBasisMatrixInv selected * A *
            rationalCanonicalSelectedSquareBasisMatrix selected) =
        rationalCanonicalBlockDiagLex
          (Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm
            (rationalCanonicalSelectedSplitHead selected))
          (Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm
            (rationalCanonicalSelectedSplitTail selected))
    rw [← hsim]
    rw [hcombine]
    rw [certificate.block_eq]
    exact rationalCanonicalBlockDiagLex_reindex Equiv.ulift.symm Equiv.ulift.symm
      (rationalCanonicalSelectedSplitHead selected)
      (rationalCanonicalSelectedSplitTail selected)
  }

/--
The companion head for the annihilator of the selected cyclic summand,
with an index type of cardinality equal to the annihilator's degree.
-/
structure RationalCanonicalSelectedCompanionBlock
    (K : Type v) (ι : Type u) [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K)
    (decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A)
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) where
  headBlock : SquareUniverse.{v, u} K
  head_companion : SingleCompanionBlockForm headBlock.A selected.annihilator
  block_card_eq_natDegree :
    Fintype.card headBlock.ι = selected.annihilator.natDegree

namespace RationalCanonicalSelectedCompanionBlock

variable {K : Type v} {ι : Type u} [Field K] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    {selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition}
variable (data : RationalCanonicalSelectedCompanionBlock K ι A decomposition selected)

/-- The index type of the head block. -/
abbrev blockIdx : Type u := data.headBlock.ι

/-- The matrix of the head block. -/
abbrev head : Matrix data.blockIdx data.blockIdx K := data.headBlock.A

/-- The stored finite enumeration of the head index. -/
abbrev fintype_blockIdx : Fintype data.blockIdx := data.headBlock.fintype_ι

/-- The stored equality decision procedure for the head index. -/
abbrev decEq_blockIdx : DecidableEq data.blockIdx := data.headBlock.decEq_ι

/-- The stored linear order on the head index. -/
abbrev linearOrder_blockIdx : LinearOrder data.blockIdx := data.headBlock.linOrder_ι

end RationalCanonicalSelectedCompanionBlock

/--
The selected annihilator polynomial supplies a standard companion head block,
indexed in the ambient universe by `ULift (Fin annihilator.natDegree)`.
-/
noncomputable def rationalCanonicalSelectedCompanionBlock
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) :
    RationalCanonicalSelectedCompanionBlock K ι A decomposition selected := by
  classical
  let headFin : Matrix (Fin selected.annihilator.natDegree)
      (Fin selected.annihilator.natDegree) K :=
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' selected.annihilator_monic).basis)
      (AdjoinRoot.powerBasis' selected.annihilator_monic).gen
  let head : Matrix (ULift.{u, 0} (Fin selected.annihilator.natDegree))
      (ULift.{u, 0} (Fin selected.annihilator.natDegree)) K :=
    Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm headFin
  exact
    { headBlock := SquareUniverse.ofMatrixWith inferInstance inferInstance inferInstance head
      head_companion := by
        change SingleCompanionBlockForm head selected.annihilator
        exact singleCompanionBlockForm_adjoinRoot_leftMulMatrix_powerBasis_ulift
            (p := selected.annihilator)
            selected.annihilator_monic
            selected.annihilator_natDegree_pos
      block_card_eq_natDegree := by
        change Fintype.card (ULift.{u, 0} (Fin selected.annihilator.natDegree)) =
          selected.annihilator.natDegree
        simp }

/--
The PID structure theorem supplies a direct sum of cyclic prime-power quotient
modules for the canonical finite torsion `K[X]`-module.
-/
noncomputable def rationalCanonicalPolynomialModuleDecompositionData
    {K : Type v} {ι : Type u} [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K)
    (data : RationalCanonicalPolynomialModuleData K ι A :=
      rationalCanonicalPolynomialModuleData A) :
    RationalCanonicalPolynomialModuleDecompositionData K ι A := by
  classical
  let h :=
    Module.equiv_directSum_of_isTorsion
      (R := K[X]) (M := RationalCanonicalMatrixPolynomialModule K ι A)
      (h' := data.finite_over_KX) data.torsion_over_KX
  let idx : Type v := Classical.choose h
  let h_idx := Classical.choose_spec h
  let fintype_idx : Fintype idx := Classical.choose h_idx
  let h_fintype := Classical.choose_spec h_idx
  let prime : idx → K[X] := Classical.choose h_fintype
  let h_prime := Classical.choose_spec h_fintype
  let prime_irreducible : ∀ i, Irreducible (prime i) := Classical.choose h_prime
  let h_irreducible := Classical.choose_spec h_prime
  let exponent : idx → Nat := Classical.choose h_irreducible
  let decomposition := Classical.choose_spec h_irreducible
  exact
    { idx := idx
      fintype_idx := fintype_idx
      prime := prime
      prime_irreducible := prime_irreducible
      exponent := exponent
      decomposition := decomposition }

/--
A two-sided similarity that puts the matrix in block diagonal form with a
`Unit`-indexed head and the corresponding tail slice. The data also records a
monic polynomial and its positive degree.
-/
structure RationalCanonicalModuleStepData
    (K : Type v) (ι : Type u) [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι K) where
  P : Matrix ι ι K
  Pinv : Matrix ι ι K
  inverse_P : HasMatrixInverse P Pinv
  cyclic_annihilator : K[X]
  cyclic_annihilator_monic : cyclic_annihilator.Monic
  cyclic_blockSize : Nat
  cyclic_blockSize_pos : 0 < cyclic_blockSize
  cyclic_blockSize_eq_natDegree : cyclic_blockSize = cyclic_annihilator.natDegree
  head : Matrix Unit Unit K
  headTailBlockEq :
    Matrix.reindex (headTailLexEquiv (α := ι)) (headTailLexEquiv (α := ι))
        (Pinv * A * P) =
      rationalCanonicalBlockDiagLex head
        (rationalCanonicalTailSlice ι (Pinv * A * P))

/--
The `Unit`-head block equation gives head-tail readiness for the conjugated
matrix `Pinv * A * P`.
-/
def RationalCanonicalModuleStepData.headTailReady
    {K : Type v} {ι : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    {A : Matrix ι ι K}
    (data : RationalCanonicalModuleStepData K ι A) :
    RationalCanonicalHeadTailBlockReady K ι (data.Pinv * A * data.P) :=
  rationalCanonicalHeadTailBlockReady_of_unit_block_eq
    data.head data.headTailBlockEq

/-- A producer of a `Unit`-head similarity step for every nonempty finite ordered matrix index. -/
structure RationalCanonicalModuleStructureBridge
    (K : Type v) [Field K] : Type (max (u + 1) v) where
  stepData :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
      (A : Matrix ι ι K) → RationalCanonicalModuleStepData K ι A

/--
For each matrix on a nonempty finite ordered index type, the producer
receives its finite torsion polynomial module facts and a PID decomposition
and supplies a `Unit`-head similarity step.
-/
structure RationalCanonicalPolynomialModuleBridge
    (K : Type v) [Field K] : Type (max (u + 1) (v + 1)) where
  stepData :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
      (A : Matrix ι ι K) →
        RationalCanonicalPolynomialModuleData K ι A →
          RationalCanonicalPolynomialModuleDecompositionData K ι A →
          RationalCanonicalModuleStepData K ι A

/-- A polynomial-module bridge specializes to the module-structure bridge. -/
noncomputable def rationalCanonicalModuleStructureBridgeOfPolynomialModuleBridge
    {K : Type v} [Field K]
    (bridge : RationalCanonicalPolynomialModuleBridge.{u, v} K) :
    RationalCanonicalModuleStructureBridge.{u, v} K where
  stepData := fun A =>
    let data := rationalCanonicalPolynomialModuleData A
    bridge.stepData A data (rationalCanonicalPolynomialModuleDecompositionData A data)

/--
A `Unit`-head module bridge supplies the similarity, its two-sided inverse,
and lift readiness for each matrix.
-/
noncomputable def rationalCanonicalStepOracleOfModuleBridge
    {K : Type v} [Field K]
    (bridge : RationalCanonicalModuleStructureBridge.{u, v} K)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] :
    RationalCanonicalStepOracle K ι where
  P := fun A => (bridge.stepData A).P
  Pinv := fun A => (bridge.stepData A).Pinv
  inverse_P := fun A => (bridge.stepData A).inverse_P
  liftReady := fun A =>
    rationalCanonicalLiftReady_of_headTailBlockReady
      (bridge.stepData A).headTailReady

/--
Every square matrix over the field has rational canonical form given a
module-structure bridge supplying a `Unit`-head step at each nonempty index.
-/
theorem exists_rational_canonical_matrix_module_bridge
    {K : Type v} [Field K]
    (bridge : RationalCanonicalModuleStructureBridge.{u, v} K)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) :
    HasRationalCanonical A := by
  let oracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        RationalCanonicalStepOracle K κ :=
    fun {κ} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ] =>
      rationalCanonicalStepOracleOfModuleBridge bridge (ι := κ)
  exact exists_rational_canonical_matrix_framework (K := K) (oracle := oracle) A

/--
A module-structure bridge yields rational canonical block witness data for
a square matrix with the `"module-structure-bridge"` designation.
-/
theorem rationalCanonicalBlockData_module_bridge
    {K : Type v} [Field K]
    (bridge : RationalCanonicalModuleStructureBridge.{u, v} K)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) :
    RationalCanonicalBridgeBlockData "module-structure-bridge" A :=
  rationalCanonicalBridgeBlockData_of_blockData "module-structure-bridge"
    (rationalCanonicalBlockData_of_hasRationalCanonical
      (exists_rational_canonical_matrix_module_bridge bridge A))

/--
Every square matrix over the field has rational canonical form given a
polynomial-module bridge supplying `Unit`-head steps.
-/
theorem exists_rational_canonical_matrix_polynomial_module_bridge
    {K : Type v} [Field K]
    (bridge : RationalCanonicalPolynomialModuleBridge.{u, v} K)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) :
    HasRationalCanonical A :=
  exists_rational_canonical_matrix_module_bridge
    (rationalCanonicalModuleStructureBridgeOfPolynomialModuleBridge bridge) A

/--
A polynomial-module bridge yields rational canonical block witness data for
a square matrix with the `"polynomial-module-bridge"` designation.
-/
theorem rationalCanonicalBlockData_polynomial_module_bridge
    {K : Type v} [Field K]
    (bridge : RationalCanonicalPolynomialModuleBridge.{u, v} K)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) :
    RationalCanonicalBridgeBlockData "polynomial-module-bridge" A :=
  rationalCanonicalBridgeBlockData_of_blockData "polynomial-module-bridge"
    (rationalCanonicalBlockData_of_hasRationalCanonical
      (exists_rational_canonical_matrix_polynomial_module_bridge bridge A))

/--
Given a module-structure bridge, each endomorphism of a finite-dimensional
vector space has a basis indexed by `ULift (Fin (Module.finrank K V))` in
which its matrix has rational canonical form.
-/
theorem exists_rational_canonical_form_module_bridge
    {K : Type v} {V : Type u} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V]
    (bridge : RationalCanonicalModuleStructureBridge.{u, v} K)
    (T : V →ₗ[K] V) :
    ∃ b : Module.Basis (ULift.{u, 0} (Fin (Module.finrank K V))) K V,
      HasRationalCanonical
        (K := K) (ι := ULift.{u, 0} (Fin (Module.finrank K V)))
        (LinearMap.toMatrix b b T) := by
  classical
  let b : Module.Basis (ULift.{u, 0} (Fin (Module.finrank K V))) K V :=
    (Module.finBasis K V).reindex Equiv.ulift.symm
  exact ⟨b, exists_rational_canonical_matrix_module_bridge
    (K := K) (ι := ULift.{u, 0} (Fin (Module.finrank K V))) bridge
    (LinearMap.toMatrix b b T)⟩

end MatDecompFormal.Instances

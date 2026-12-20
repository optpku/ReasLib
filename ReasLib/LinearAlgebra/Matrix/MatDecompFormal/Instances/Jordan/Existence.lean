/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.Universe
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Jordan.Direct
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.RationalCanonical.BlockStrategy

/-!
# Jordan Form: Framework Entry

This file assembles the Jordan descent strategy through the project square
descent framework.  The theorem is conditional on `JordanStepOracle`;
constructing that oracle from rational canonical form or primary decomposition
is the remaining algebraic work.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework
open scoped Polynomial

/-- Universe-level base case for the Jordan target. -/
theorem jordan_base_univ
    {K : Type u} [Field K] (x : SquareUniverse K) :
    ((∀ (x_sub : PosSquareUniverse K), (x_sub : SquareUniverse K) ≠ x) ∨
      squareSubtypeμ x ≤ squareSubtypeμBase) →
      Jordan_P x := by
  intro hx _hsplit
  have hzero : Fintype.card x.ι = 0 :=
    squareSubtypeBaseDimEqZero x hx
  exact @base_jordan_empty K x.ι inferInstance x.fintype_ι x.decEq_ι x.linOrder_ι
    (Fintype.card_eq_zero_iff.mp hzero) x.A

/--
Block-slice witness for a positive square-universe object.

This is the sliceability payload: it depends on the actual matrix being sliced,
and therefore supports matrix-dependent block/complement types.
-/
structure JordanBlockSliceWitness
    {K : Type u} [Field K] (x_sub : PosSquareUniverse K) where
  β : Type u
  fintype_β : Fintype β
  decEq_β : DecidableEq β
  linOrder_β : LinearOrder β
  γ : Type u
  fintype_γ : Fintype γ
  decEq_γ : DecidableEq γ
  linOrder_γ : LinearOrder γ
  ready :
    @JordanBlockStepReady K x_sub.1.ι inferInstance
      x_sub.1.fintype_ι x_sub.1.decEq_ι x_sub.1.linOrder_ι
      β fintype_β decEq_β linOrder_β γ fintype_γ decEq_γ linOrder_γ x_sub.1.A

/-- The square-universe recursive slice selected by a block-slice witness. -/
noncomputable def JordanBlockSliceWitness.slice
    {K : Type u} [Field K] {x_sub : PosSquareUniverse K}
    (w : JordanBlockSliceWitness x_sub) :
    SquareUniverse K :=
  let e := @JordanBlockStepReady.e K x_sub.1.ι inferInstance
    x_sub.1.fintype_ι x_sub.1.decEq_ι x_sub.1.linOrder_ι
    w.β w.fintype_β w.decEq_β w.linOrder_β w.γ w.fintype_γ w.decEq_γ w.linOrder_γ
    x_sub.1.A w.ready
  SquareUniverse.ofMatrixWith
    w.fintype_γ w.decEq_γ w.linOrder_γ (jordanBlockSlice e x_sub.1.A)

/--
One dependent block-descent step for a positive square-universe object.

The transformed matrix has the same ambient index as `x_sub`; its recursive
slice may have a matrix-dependent complement type.
-/
structure JordanBlockDriverStepData
    {K : Type u} [Field K] (x_sub : PosSquareUniverse K) where
  B : Matrix x_sub.1.ι x_sub.1.ι K
  P : Matrix x_sub.1.ι x_sub.1.ι K
  invertible_P : InvertibleMatrix P
  B_eq : B = P⁻¹ * x_sub.1.A * P
  witness :
    JordanBlockSliceWitness
      (⟨SquareUniverse.ofMatrix B, x_sub.2⟩ : PosSquareUniverse K)

/-- The transformed positive universe object produced by a block-driver step. -/
noncomputable def JordanBlockDriverStepData.target
    {K : Type u} [Field K] {x_sub : PosSquareUniverse K}
    (data : JordanBlockDriverStepData x_sub) :
    PosSquareUniverse K :=
  ⟨SquareUniverse.ofMatrix data.B, x_sub.2⟩

/-- Block-driver oracle: every positive object has a concrete block step. -/
structure JordanBlockDriverOracle
    (K : Type u) [Field K] : Type (u + 1) where
  step : ∀ (x_sub : PosSquareUniverse K), JordanBlockDriverStepData x_sub

/--
A uniform proof that a single companion block over a field has Jordan form
whenever its companion polynomial splits over the field.
-/
structure JordanCompanionBlockBridge
    (K : Type u) [Field K] : Type (u + 1) where
  companion_hasJordan_of_splits :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
      {C : Matrix ι ι K} {p : K[X]},
      SingleCompanionBlockForm C p →
        p.Splits →
          HasJordanMatrix C

/--
Degree-one companion blocks are already Jordan blocks up to the one-dimensional
matrix API.  This is the leaf case for the split companion-block bridge.
-/
theorem singleCompanionBlockForm_hasJordan_of_natDegree_eq_one
    {K : Type u} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {C : Matrix ι ι K} {p : K[X]}
    (hC : SingleCompanionBlockForm C p)
    (hdeg : p.natDegree = 1) :
    HasJordanMatrix C := by
  exact hasJordanMatrix_of_card_eq_one
    (A := C)
    (by
      rw [singleCompanionBlockForm_card_eq_natDegree hC]
      exact hdeg)

/-- A factorization of a polynomial into positive powers of distinct linear factors,
with a finite enumeration of the roots and their multiplicities. -/
structure JordanSplitPolynomialFactorization
    (K : Type u) [Field K] (p : K[X]) : Type (u + 1) where
  rootIdx : Type u
  fintype_rootIdx : Fintype rootIdx
  decEq_rootIdx : DecidableEq rootIdx
  eigenvalue : rootIdx → K
  eigenvalue_injective : Function.Injective eigenvalue
  exponent : rootIdx → Nat
  exponent_pos : ∀ r, 0 < exponent r
  factorization :
    p = ∏ r ∈ @Finset.univ rootIdx fintype_rootIdx,
      (Polynomial.X - Polynomial.C (eigenvalue r)) ^ exponent r

/-- A polynomial factored into powers of linear factors splits over the coefficient field. -/
theorem JordanSplitPolynomialFactorization.splits
    {K : Type u} [Field K] {p : K[X]}
    (F : JordanSplitPolynomialFactorization K p) : p.Splits := by
  rw [F.factorization]
  exact Polynomial.Splits.prod fun r _ =>
    (Polynomial.Splits.X_sub_C (F.eigenvalue r)).pow (F.exponent r)

/-- Factor a monic split polynomial of positive degree using its distinct roots and
their root multiplicities. -/
noncomputable def JordanSplitPolynomialFactorization.ofSplits
    {K : Type u} [Field K] {p : K[X]}
    (hp : p.Monic) (_hpos : 0 < p.natDegree) (hsplit : p.Splits) :
    JordanSplitPolynomialFactorization K p := by
  classical
  refine {
    rootIdx := {a : K // a ∈ p.roots.toFinset}
    fintype_rootIdx := inferInstance
    decEq_rootIdx := inferInstance
    eigenvalue := fun a => a.1
    eigenvalue_injective := ?_
    exponent := fun a => p.rootMultiplicity a.1
    exponent_pos := ?_
    factorization := ?_
  }
  · intro a b h
    exact Subtype.ext h
  · intro a
    have hmemRoots : a.1 ∈ p.roots := by
      exact Multiset.mem_toFinset.mp a.2
    have hcount : 0 < p.roots.count a.1 := by
      exact Multiset.count_pos.2 hmemRoots
    simpa [Polynomial.count_roots] using hcount
  · have hroots :
        p = Polynomial.C p.leadingCoeff *
          (p.roots.map fun a => Polynomial.X - Polynomial.C a).prod := by
      exact hsplit.eq_prod_roots
    have hmonicCoeff : Polynomial.C p.leadingCoeff = (1 : K[X]) := by
      rw [hp.leadingCoeff]
      simp
    have hrootsMonic :
        p = (p.roots.map fun a => Polynomial.X - Polynomial.C a).prod := by
      simpa [hmonicCoeff] using hroots
    have hfinset :
        (p.roots.map fun a => Polynomial.X - Polynomial.C a).prod =
          p.roots.toFinset.prod fun a =>
            (Polynomial.X - Polynomial.C a) ^ p.rootMultiplicity a := by
      exact Polynomial.prod_multiset_root_eq_finset_root (p := p)
    calc
      p = (p.roots.map fun a => Polynomial.X - Polynomial.C a).prod := hrootsMonic
      _ = p.roots.toFinset.prod fun a =>
            (Polynomial.X - Polynomial.C a) ^ p.rootMultiplicity a := hfinset
      _ = ∏ r : {a : K // a ∈ p.roots.toFinset},
            (Polynomial.X - Polynomial.C r.1) ^ p.rootMultiplicity r.1 := by
        exact Finset.prod_subtype
          (s := p.roots.toFinset)
          (p := fun a => a ∈ p.roots.toFinset)
          (by intro a; rfl)
          (fun a => (Polynomial.X - Polynomial.C a) ^ p.rootMultiplicity a)

/--
A uniform construction of a factorization into positive powers of distinct
linear factors for each monic split polynomial of positive degree over a field.
-/
structure JordanSplitPolynomialFactorizationBridge
    (K : Type u) [Field K] : Type (u + 1) where
  factorization_of_splits :
    ∀ {p : K[X]},
      p.Monic →
        0 < p.natDegree →
          p.Splits →
            JordanSplitPolynomialFactorization K p

/-- Factor monic split polynomials of positive degree over a field by enumerating
their roots and taking the corresponding root multiplicities. -/
noncomputable def jordanSplitPolynomialFactorizationBridge
    (K : Type u) [Field K] :
    JordanSplitPolynomialFactorizationBridge K where
  factorization_of_splits := JordanSplitPolynomialFactorization.ofSplits

/-- Jordan form for companion blocks whose polynomials are given as explicit
products of positive powers of distinct linear factors. -/
structure JordanFactorizedCompanionBlockBridge
    (K : Type u) [Field K] : Type (u + 1) where
  companion_hasJordan_of_factorization :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
      {C : Matrix ι ι K} {p : K[X]},
      SingleCompanionBlockForm C p →
        JordanSplitPolynomialFactorization K p →
          HasJordanMatrix C

/-- Jordan form for companion blocks with an explicit linear-power factorization
follows from Jordan form for companion blocks of split polynomials. -/
def JordanFactorizedCompanionBlockBridge.ofCompanionBlockBridge
    {K : Type u} [Field K] (bridge : JordanCompanionBlockBridge K) :
    JordanFactorizedCompanionBlockBridge K where
  companion_hasJordan_of_factorization hC F :=
    bridge.companion_hasJordan_of_splits hC F.splits

/-- Jordan form for companion blocks on finite ordered index types whose
polynomials are positive powers of a single linear factor. -/
structure JordanLinearPowerCompanionBlockBridge
    (K : Type u) [Field K] : Type (u + 1) where
  companion_hasJordan_of_linear_power :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
      {C : Matrix ι ι K} (lam : K) (n : Nat),
      0 < n →
        SingleCompanionBlockForm C
          ((Polynomial.X - Polynomial.C lam) ^ n) →
          HasJordanMatrix C

/-- Transport Jordan form for the standard companion matrices of positive
linear powers to companion blocks on arbitrary finite ordered index types. -/
def JordanLinearPowerCompanionBlockBridge.ofCompanionMatrixFin
    {K : Type u} [Field K]
    (h : ∀ (lam : K) (n : Nat), 0 < n →
      HasJordanMatrix (companionMatrixFin ((Polynomial.X - Polynomial.C lam) ^ n))) :
    JordanLinearPowerCompanionBlockBridge K where
  companion_hasJordan_of_linear_power := by
    intro ι _ _ _ C lam n hn hC
    classical
    rcases hC.2.2.2 with ⟨e, he⟩
    have hStd : HasJordanMatrix (Matrix.reindex e e C) := by
      rw [he]
      exact h lam n hn
    have hBack :
        HasJordanMatrix (Matrix.reindex e.symm e.symm (Matrix.reindex e e C)) :=
      hasJordanMatrix_reindex_fin e hStd
    simpa [Matrix.reindex_apply, Matrix.submatrix_submatrix, Function.comp_def] using! hBack

/--
The chain-basis change matrix for the companion block of `(X - C lam)^n`.

Column `j` records the coefficients in the power basis of
`(X - C lam)^(n - 1 - j)`.  The explicit low-dimensional matrices below are
instances of this binomial formula.
-/
def linearPowerCompanionChange
    {K : Type u} [Field K] (lam : K) (n : Nat) :
    Matrix (Fin n) (Fin n) K :=
  fun i j =>
    if (i : Nat) ≤ n - 1 - (j : Nat) then
      (Nat.choose (n - 1 - (j : Nat)) (i : Nat) : K) *
        (-lam) ^ (n - 1 - (j : Nat) - (i : Nat))
    else
      0

/--
The inverse chain-basis change matrix for `(X - C lam)^n`.

This is the inverse binomial transform to `linearPowerCompanionChange`; row `r`
extracts the coefficient of `(X - C lam)^(n - 1 - r)` from a power-basis vector.
-/
def linearPowerCompanionChangeInv
    {K : Type u} [Field K] (lam : K) (n : Nat) :
    Matrix (Fin n) (Fin n) K :=
  fun r c =>
    if n - 1 - (r : Nat) ≤ (c : Nat) then
      (Nat.choose (c : Nat) (n - 1 - (r : Nat)) : K) *
        lam ^ ((c : Nat) - (n - 1 - (r : Nat)))
    else
      0

/--
The entries of `linearPowerCompanionChange` are coefficients of the chain
polynomials `(X - C lam)^(n - 1 - j)` in the power basis.
-/
theorem linearPowerCompanionChange_eq_coeff_X_sub_C_pow
    {K : Type u} [Field K] (lam : K) {n : Nat} (i j : Fin n) :
    linearPowerCompanionChange lam n i j =
      (((Polynomial.X - Polynomial.C lam) ^
        (n - 1 - (j : Nat)) : K[X]).coeff (i : Nat)) := by
  rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.coeff_X_add_C_pow]
  by_cases h : (i : Nat) ≤ n - 1 - (j : Nat)
  · simp [linearPowerCompanionChange, h]
    ring
  · have hlt : n - 1 - (j : Nat) < (i : Nat) := Nat.lt_of_not_ge h
    simp [linearPowerCompanionChange, h, Nat.choose_eq_zero_of_lt hlt]

/--
The entries of `linearPowerCompanionChangeInv` are coefficients of
`X^c = ((X - C lam) + C lam)^c` in the shifted chain basis.
-/
theorem linearPowerCompanionChangeInv_eq_coeff_X_add_C_pow
    {K : Type u} [Field K] (lam : K) {n : Nat} (r c : Fin n) :
    linearPowerCompanionChangeInv lam n r c =
      (((Polynomial.X + Polynomial.C lam) ^ (c : Nat) : K[X]).coeff
        (n - 1 - (r : Nat))) := by
  rw [Polynomial.coeff_X_add_C_pow]
  by_cases h : n - 1 - (r : Nat) ≤ (c : Nat)
  · simp [linearPowerCompanionChangeInv, h]
    ring
  · have hlt : (c : Nat) < n - 1 - (r : Nat) := Nat.lt_of_not_ge h
    simp [linearPowerCompanionChangeInv, h, Nat.choose_eq_zero_of_lt hlt]

/--
Translating the chain polynomial `(X - C lam)^k` by `X + C lam` recovers the
ordinary monomial `X^k`.
-/
theorem linearPowerCompanion_chain_comp_X_add_C
    {K : Type u} [Field K] (lam : K) (k : Nat) :
    (((Polynomial.X - Polynomial.C lam) ^ k : K[X]).comp
      (Polynomial.X + Polynomial.C lam)) = Polynomial.X ^ k := by
  rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  simp

/--
Coefficient form of `linearPowerCompanion_chain_comp_X_add_C`.
-/
theorem linearPowerCompanion_chain_comp_X_add_C_coeff
    {K : Type u} [Field K] (lam : K) (k m : Nat) :
    ((((Polynomial.X - Polynomial.C lam) ^ k : K[X]).comp
      (Polynomial.X + Polynomial.C lam)).coeff m) =
      if m = k then 1 else 0 := by
  rw [linearPowerCompanion_chain_comp_X_add_C]
  exact Polynomial.coeff_X_pow k m

/-- Entries above the chain-basis support of `linearPowerCompanionChange` vanish. -/
theorem linearPowerCompanionChange_eq_zero_of_lt
    {K : Type u} [Field K] (lam : K) {n : Nat} (i j : Fin n)
    (h : n - 1 - (j : Nat) < (i : Nat)) :
    linearPowerCompanionChange lam n i j = 0 := by
  simp [linearPowerCompanionChange, Nat.not_le_of_gt h]

/-- Entries below the support of the inverse binomial change matrix vanish. -/
theorem linearPowerCompanionChangeInv_eq_zero_of_lt
    {K : Type u} [Field K] (lam : K) {n : Nat} (r c : Fin n)
    (h : (c : Nat) < n - 1 - (r : Nat)) :
    linearPowerCompanionChangeInv lam n r c = 0 := by
  simp [linearPowerCompanionChangeInv, Nat.not_le_of_gt h]

/--
The anti-diagonal entries of the chain-basis change matrix are `1`.

The row `n - 1 - j` is represented by an arbitrary `Fin n` value `i`; this
form avoids constructing a dependent `Fin` term from subtraction.
-/
theorem linearPowerCompanionChange_antidiagonal
    {K : Type u} [Field K] (lam : K) {n : Nat} (i j : Fin n)
    (hij : (i : Nat) = n - 1 - (j : Nat)) :
    linearPowerCompanionChange lam n i j = 1 := by
  simp [linearPowerCompanionChange, hij]

/--
The anti-diagonal entries of the inverse binomial change matrix are `1`.
-/
theorem linearPowerCompanionChangeInv_antidiagonal
    {K : Type u} [Field K] (lam : K) {n : Nat} (r c : Fin n)
    (hrc : (c : Nat) = n - 1 - (r : Nat)) :
    linearPowerCompanionChangeInv lam n r c = 1 := by
  simp [linearPowerCompanionChangeInv, hrc]

/--
The exponent-one linear-power companion case is the already-proved
one-dimensional companion leaf.
-/
theorem companion_hasJordan_of_linear_power_one
    {K : Type u} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {C : Matrix ι ι K} (lam : K)
    (hC : SingleCompanionBlockForm C
      ((Polynomial.X - Polynomial.C lam) ^ (1 : Nat))) :
    HasJordanMatrix C := by
  exact singleCompanionBlockForm_hasJordan_of_natDegree_eq_one
    hC
    (by simp)

/--
A single-root split-factorization reduces the companion-block obligation to
the linear-power companion bridge.
-/
theorem companion_hasJordan_of_single_root_factorization
    {K : Type u} [Field K]
    (bridge : JordanLinearPowerCompanionBlockBridge K)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {C : Matrix ι ι K} {p : K[X]}
    (hC : SingleCompanionBlockForm C p)
    (factorization : JordanSplitPolynomialFactorization K p)
    [Unique factorization.rootIdx] :
    HasJordanMatrix C := by
  classical
  let r₀ : factorization.rootIdx := default
  let q : K[X] :=
    (Polynomial.X - Polynomial.C (factorization.eigenvalue r₀)) ^
      factorization.exponent r₀
  have hpq : p = q := by
    have hprod :
        (∏ r ∈ @Finset.univ factorization.rootIdx factorization.fintype_rootIdx,
            (Polynomial.X - Polynomial.C (factorization.eigenvalue r)) ^
              factorization.exponent r) = q := by
      simp only [@Finset.univ_unique factorization.rootIdx factorization.fintype_rootIdx _,
        Finset.prod_singleton, q, r₀]
    exact factorization.factorization.trans hprod
  have hCq :
      SingleCompanionBlockForm C q := by
    simpa [hpq] using hC
  exact bridge.companion_hasJordan_of_linear_power
    (factorization.eigenvalue r₀)
    (factorization.exponent r₀)
    (factorization.exponent_pos r₀)
    hCq

/--
A single-root factorization with a known exponent rewrites the companion block
to the corresponding linear-power companion block.
-/
theorem singleCompanionBlockForm_of_single_root_factorization_exponent_eq
    {K : Type u} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {C : Matrix ι ι K} {p : K[X]}
    (hC : SingleCompanionBlockForm C p)
    (factorization : JordanSplitPolynomialFactorization K p)
    [Unique factorization.rootIdx]
    {n : Nat}
    (hexp : factorization.exponent default = n) :
    SingleCompanionBlockForm C
      ((Polynomial.X - Polynomial.C (factorization.eigenvalue default)) ^ n) := by
  classical
  let r₀ : factorization.rootIdx := default
  let q : K[X] :=
    (Polynomial.X - Polynomial.C (factorization.eigenvalue r₀)) ^
      factorization.exponent r₀
  have hpq : p = q := by
    have hprod :
        (∏ r ∈ @Finset.univ factorization.rootIdx factorization.fintype_rootIdx,
            (Polynomial.X - Polynomial.C (factorization.eigenvalue r)) ^
              factorization.exponent r) = q := by
      simp only [@Finset.univ_unique factorization.rootIdx factorization.fintype_rootIdx _,
        Finset.prod_singleton, q, r₀]
    exact factorization.factorization.trans hprod
  have hq :
      q =
        (Polynomial.X - Polynomial.C (factorization.eigenvalue default)) ^ n := by
    simp [q, r₀, hexp]
  simpa [hpq, hq] using hC

/--
A single-root factorization with exponent one is completely discharged by the
degree-one companion leaf.
-/
theorem companion_hasJordan_of_single_root_exponent_one_factorization
    {K : Type u} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {C : Matrix ι ι K} {p : K[X]}
    (hC : SingleCompanionBlockForm C p)
    (factorization : JordanSplitPolynomialFactorization K p)
    [Unique factorization.rootIdx]
    (hexp : factorization.exponent default = 1) :
    HasJordanMatrix C := by
  classical
  let r₀ : factorization.rootIdx := default
  let q : K[X] :=
    (Polynomial.X - Polynomial.C (factorization.eigenvalue r₀)) ^
      factorization.exponent r₀
  have hpq : p = q := by
    have hprod :
        (∏ r ∈ @Finset.univ factorization.rootIdx factorization.fintype_rootIdx,
            (Polynomial.X - Polynomial.C (factorization.eigenvalue r)) ^
              factorization.exponent r) = q := by
      simp only [@Finset.univ_unique factorization.rootIdx factorization.fintype_rootIdx _,
        Finset.prod_singleton, q, r₀]
    exact factorization.factorization.trans hprod
  have hq :
      q = (Polynomial.X - Polynomial.C (factorization.eigenvalue r₀)) ^ (1 : Nat) := by
    simp [q, r₀, hexp]
  have hCq :
      SingleCompanionBlockForm C
        ((Polynomial.X - Polynomial.C (factorization.eigenvalue r₀)) ^ (1 : Nat)) := by
    simpa [hpq, hq] using hC
  exact companion_hasJordan_of_linear_power_one
    (factorization.eigenvalue r₀)
    hCq

/--
A factorization procedure for monic split polynomials of positive degree,
together with a proof of Jordan form for companion blocks given such a factorization.
-/
structure JordanSplitCompanionBlockBridge
    (K : Type u) [Field K] : Type (u + 1) where
  factorizationBridge : JordanSplitPolynomialFactorizationBridge K
  factorizedCompanionBridge : JordanFactorizedCompanionBlockBridge K

/--
A companion block of a split polynomial has Jordan form if monic split polynomials
of positive degree can be factored into linear powers and companion blocks with
such factorizations have Jordan form.
-/
noncomputable def JordanSplitCompanionBlockBridge.toCompanionBlockBridge
    {K : Type u} [Field K]
    (bridge : JordanSplitCompanionBlockBridge K) :
    JordanCompanionBlockBridge K where
  companion_hasJordan_of_splits := by
    intro ι _ _ _ C p hC hsplit
    exact bridge.factorizedCompanionBridge.companion_hasJordan_of_factorization
      hC
      (bridge.factorizationBridge.factorization_of_splits
        hC.1 hC.2.1 hsplit)

/--
A rational canonical cyclic-block oracle with a splitting law for its selected
cyclic annihilator whenever the input matrix has split characteristic polynomial,
and a proof of Jordan form for companion blocks of split polynomials.
-/
structure JordanRCFSplitBlockBridge
    (K : Type u) [Field K] : Type (u + 1) where
  rcfOracle : RationalCanonicalBlockStepOracle.{u, u} K
  cyclic_annihilator_splits :
    ∀ (x_sub : PosSquareUniverse K)
      (_hsplit : x_sub.1.A.charpoly.Splits),
      let step := rationalCanonicalBlockStep rcfOracle x_sub
      step.cyclic_annihilator.Splits
  companionBridge : JordanCompanionBlockBridge K

/--
A rational canonical cyclic-block oracle whose selected cyclic annihilator
divides the input characteristic polynomial, together with a proof of Jordan
form for companion blocks of split polynomials.
-/
structure JordanRCFAnnihilatorDivisibilityBridge
    (K : Type u) [Field K] : Type (u + 1) where
  rcfOracle : RationalCanonicalBlockStepOracle.{u, u} K
  cyclic_annihilator_dvd_charpoly :
    ∀ (x_sub : PosSquareUniverse K),
      let step := rationalCanonicalBlockStep rcfOracle x_sub
      step.cyclic_annihilator ∣ x_sub.1.A.charpoly
  companionBridge : JordanCompanionBlockBridge K

/--
If the selected cyclic annihilator divides the input matrix's characteristic
polynomial, it splits whenever that characteristic polynomial splits.
-/
noncomputable def JordanRCFAnnihilatorDivisibilityBridge.toSplitBlockBridge
    {K : Type u} [Field K]
    (bridge : JordanRCFAnnihilatorDivisibilityBridge K) :
    JordanRCFSplitBlockBridge K where
  rcfOracle := bridge.rcfOracle
  cyclic_annihilator_splits := by
    intro x_sub hsplit
    let step := rationalCanonicalBlockStep bridge.rcfOracle x_sub
    exact hsplit.of_dvd (Matrix.charpoly_monic x_sub.1.A).ne_zero
      (bridge.cyclic_annihilator_dvd_charpoly x_sub)
  companionBridge := bridge.companionBridge

/--
A rational canonical cyclic-block oracle whose selected head characteristic
polynomial equals the selected cyclic annihilator, together with a proof of
Jordan form for companion blocks of split polynomials.
-/
structure JordanRCFCompanionCharpolyBridge
    (K : Type u) [Field K] : Type (u + 1) where
  rcfOracle : RationalCanonicalBlockStepOracle.{u, u} K
  companion_head_charpoly :
    ∀ (x_sub : PosSquareUniverse K),
      let step := rationalCanonicalBlockStep rcfOracle x_sub
      step.head.charpoly = step.cyclic_annihilator
  companionBridge : JordanCompanionBlockBridge K

/--
The companion-head characteristic-polynomial bridge follows from the concrete
RCF block payload: the selected head is a verified single companion block for
the selected cyclic annihilator.
-/
noncomputable def JordanRCFCompanionCharpolyBridge.ofCompanionBridge
    {K : Type u} [Field K]
    (rcfOracle : RationalCanonicalBlockStepOracle.{u, u} K)
    (companionBridge : JordanCompanionBlockBridge K) :
    JordanRCFCompanionCharpolyBridge K where
  rcfOracle := rcfOracle
  companion_head_charpoly := by
    intro x_sub
    let step := rationalCanonicalBlockStep rcfOracle x_sub
    exact singleCompanionBlockForm_charpoly step.head_companion
  companionBridge := companionBridge

/--
If the selected head characteristic polynomial equals the selected cyclic
annihilator, the annihilator divides the input characteristic polynomial.
-/
noncomputable def JordanRCFCompanionCharpolyBridge.toAnnihilatorDivisibilityBridge
    {K : Type u} [Field K]
    (bridge : JordanRCFCompanionCharpolyBridge K) :
    JordanRCFAnnihilatorDivisibilityBridge K where
  rcfOracle := bridge.rcfOracle
  cyclic_annihilator_dvd_charpoly := by
    intro x_sub
    let step := rationalCanonicalBlockStep bridge.rcfOracle x_sub
    have hhead_dvd :
        step.head.charpoly ∣ x_sub.1.A.charpoly :=
      rationalCanonicalBlockStep_head_charpoly_dvd_charpoly bridge.rcfOracle x_sub
    simpa [(bridge.companion_head_charpoly x_sub).symm] using hhead_dvd
  companionBridge := bridge.companionBridge

/--
For an input matrix with split characteristic polynomial, the selected cyclic
step gives a Jordan head and its complementary slice in the conjugate formed
with the supplied inverse. The head and tail retain the index data of the step.
-/
noncomputable def JordanRCFSplitBlockBridge.blockSliceWitness
    {K : Type u} [Field K]
    (bridge : JordanRCFSplitBlockBridge K)
    (x_sub : PosSquareUniverse K)
    (hsplit : x_sub.1.A.charpoly.Splits) :
    JordanBlockSliceWitness
      (⟨SquareUniverse.ofMatrix
        (rationalCanonicalBlockStepMatrix bridge.rcfOracle x_sub),
        x_sub.2⟩ :
        PosSquareUniverse K) := by
  classical
  let step := rationalCanonicalBlockStep bridge.rcfOracle x_sub
  let B : Matrix x_sub.1.ι x_sub.1.ι K := step.Pinv * x_sub.1.A * step.P
  have hHeadJordan : HasJordanMatrix step.head :=
    bridge.companionBridge.companion_hasJordan_of_splits
      step.head_companion
      (bridge.cyclic_annihilator_splits x_sub hsplit)
  have hReady :
      JordanBlockStepReady K x_sub.1.ι step.blockIdx step.tailIdx B := by
    refine {
      e := step.splitIndex
      head := step.head
      head_hasJordan := hHeadJordan
      head_nonempty := ?_
      block_eq := ?_
    }
    · exact Fintype.card_pos_iff.mp (by
        rw [step.block_card_eq]
        exact step.cyclic_blockSize_pos)
    · have hblock :
          Matrix.reindex step.splitIndex step.splitIndex B =
            jordanBlockDiagLex step.head step.tail := by
        simpa [B, rationalCanonicalBlockDiagLex, jordanBlockDiagLex] using
          step.block_eq
      have htail : jordanBlockSlice step.splitIndex B = step.tail := by
        unfold jordanBlockSlice
        rw [hblock]
        ext i j
        change (Matrix.fromBlocks step.head 0 0 step.tail) (Sum.inr i) (Sum.inr j) =
          step.tail i j
        rfl
      rw [htail]
      exact hblock
  exact {
    β := step.blockIdx
    fintype_β := step.fintype_blockIdx
    decEq_β := step.decEq_blockIdx
    linOrder_β := step.linearOrder_blockIdx
    γ := step.tailIdx
    fintype_γ := step.fintype_tailIdx
    decEq_γ := step.decEq_tailIdx
    linOrder_γ := step.linearOrder_tailIdx
    ready := hReady
  }

/--
For split characteristic polynomials, cyclic-step similarity transports
Jordan form back to the input matrix, and Jordan form of the recursive tail
lifts using the split companion head.
-/
noncomputable def jordan_rcf_split_block_proofData
    (K : Type u) [Field K]
    (bridge : JordanRCFSplitBlockBridge K) :
    SquareProofData Jordan_P
      (rationalCanonicalBlockSliceData bridge.rcfOracle) where
  transport_sub := by
    intro x_sub y_sub hrel hPy hsplitX
    subst y_sub
    have hsplitB :
        (rationalCanonicalBlockStepMatrix bridge.rcfOracle x_sub).charpoly.Splits := by
      let step := rationalCanonicalBlockStep bridge.rcfOracle x_sub
      have hchar :
          (rationalCanonicalBlockStepMatrix bridge.rcfOracle x_sub).charpoly =
            x_sub.1.A.charpoly := by
        have hInvUnit : InvertibleMatrix step.P :=
          invertibleMatrix_of_hasMatrixInverse step.inverse_P
        have hPinv : step.P⁻¹ = step.Pinv :=
          Matrix.inv_eq_left_inv step.inverse_P.1
        simpa [rationalCanonicalBlockStepMatrix, hPinv] using
          (jordan_similarity_charpoly
            (P := step.P)
            (A := x_sub.1.A)
            hInvUnit)
      simpa [hchar] using hsplitX
    have hJordanB :
        HasJordanMatrix (rationalCanonicalBlockStepMatrix bridge.rcfOracle x_sub) :=
      hPy hsplitB
    let step := rationalCanonicalBlockStep bridge.rcfOracle x_sub
    have hInvUnit : InvertibleMatrix step.P :=
      invertibleMatrix_of_hasMatrixInverse step.inverse_P
    have hPinv : step.P⁻¹ = step.Pinv :=
      Matrix.inv_eq_left_inv step.inverse_P.1
    exact jordan_transport_similarity
      hInvUnit
      (by simp [rationalCanonicalBlockStepMatrix, step, hPinv])
      hJordanB
  lift_from_slice_sub := by
    intro y_sub _ hSlice hsplitY
    let step := rationalCanonicalBlockStep bridge.rcfOracle y_sub
    let B : Matrix y_sub.1.ι y_sub.1.ι K := step.Pinv * y_sub.1.A * step.P
    have hHeadJordan : HasJordanMatrix step.head :=
      bridge.companionBridge.companion_hasJordan_of_splits
        step.head_companion
        (bridge.cyclic_annihilator_splits y_sub hsplitY)
    let hReady :
        JordanBlockStepReady K y_sub.1.ι step.blockIdx step.tailIdx B := {
      e := step.splitIndex
      head := step.head
      head_hasJordan := hHeadJordan
      head_nonempty := Fintype.card_pos_iff.mp (by
        rw [step.block_card_eq]
        exact step.cyclic_blockSize_pos)
      block_eq := by
        have hblock :
            Matrix.reindex step.splitIndex step.splitIndex B =
              jordanBlockDiagLex step.head step.tail := by
          simpa [B, rationalCanonicalBlockDiagLex, jordanBlockDiagLex] using
            step.block_eq
        have htail : jordanBlockSlice step.splitIndex B = step.tail := by
          unfold jordanBlockSlice
          rw [hblock]
          ext i j
          change (Matrix.fromBlocks step.head 0 0 step.tail) (Sum.inr i) (Sum.inr j) =
            step.tail i j
          rfl
        rw [htail]
        exact hblock
    }
    have hTail' :
        (jordanBlockSlice hReady.e B).charpoly.Splits →
          HasJordanMatrix (jordanBlockSlice hReady.e B) := by
      intro hsplitTail
      change
        HasJordanMatrix (jordanBlockSlice step.splitIndex B)
      change
        (jordanBlockSlice step.splitIndex B).charpoly.Splits
        at hsplitTail
      have htail : jordanBlockSlice hReady.e B = step.tail := by
        change jordanBlockSlice step.splitIndex B = step.tail
        unfold jordanBlockSlice
        have hblock :
            Matrix.reindex step.splitIndex step.splitIndex B =
              jordanBlockDiagLex step.head step.tail := by
          simpa [B, rationalCanonicalBlockDiagLex, jordanBlockDiagLex] using
            step.block_eq
        rw [hblock]
        ext i j
        change (Matrix.fromBlocks step.head 0 0 step.tail) (Sum.inr i) (Sum.inr j) =
          step.tail i j
        rfl
      have hsplitTail' : step.tail.charpoly.Splits := by
        rwa [htail] at hsplitTail
      have hTailJordan : HasJordanMatrix step.tail := by
        exact hSlice hsplitTail'
      rwa [htail]
    have hInvUnit : InvertibleMatrix step.P :=
      invertibleMatrix_of_hasMatrixInverse step.inverse_P
    have hPinv : step.P⁻¹ = step.Pinv :=
      Matrix.inv_eq_left_inv step.inverse_P.1
    have hsplitB : B.charpoly.Splits := by
      have hchar : B.charpoly = y_sub.1.A.charpoly := by
        simpa [B, hPinv] using
          (jordan_similarity_charpoly
            (P := step.P)
            (A := y_sub.1.A)
            hInvUnit)
      simpa [hchar] using hsplitY
    have hJordanB : HasJordanMatrix B :=
      jordanLiftReady_of_blockStepReady hReady hTail' hsplitB
    exact jordan_transport_similarity
      hInvUnit
      (by simp [B, hPinv])
      hJordanB

/-- RCF-backed split block Jordan induction instance. -/
noncomputable def jordan_rcf_split_block_framework_inst
    (K : Type u) [Field K]
    (bridge : JordanRCFSplitBlockBridge K) :
    SquareSubtypeInductionInstance K :=
  mkSquareSubtypeInductionInstance
    Jordan_P
    jordan_base_univ
    (rationalCanonicalBlockSliceData bridge.rcfOracle)
    (rationalCanonicalBlockReach bridge.rcfOracle)
    (jordan_rcf_split_block_proofData K bridge)

/--
A square matrix with split characteristic polynomial has Jordan form given a
cyclic-block oracle that preserves splitting in the selected annihilator and a
proof of Jordan form for companion blocks of split polynomials.
-/
theorem exists_jordan_matrix_framework_rcf_split_bridge
    {K : Type u} [Field K]
    (bridge : JordanRCFSplitBlockBridge K)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K)
    (hsplit : A.charpoly.Splits) :
    HasJordanMatrix A := by
  have hP :
      (jordan_rcf_split_block_framework_inst K bridge).P
        (SquareUniverse.ofMatrix A) :=
    SquareSubtypeInductionInstance.prove_for_matrix
      (inst := jordan_rcf_split_block_framework_inst K bridge) A
  exact hP hsplit

/--
A square matrix with split characteristic polynomial has Jordan form if each
selected cyclic annihilator divides the corresponding characteristic polynomial
and companion blocks of split polynomials have Jordan form.
-/
theorem exists_jordan_matrix_framework_rcf_divisibility_bridge
    {K : Type u} [Field K]
    (bridge : JordanRCFAnnihilatorDivisibilityBridge K)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K)
    (hsplit : A.charpoly.Splits) :
    HasJordanMatrix A :=
  exists_jordan_matrix_framework_rcf_split_bridge
    bridge.toSplitBlockBridge A hsplit

/--
A square matrix with split characteristic polynomial has Jordan form if each
selected head characteristic polynomial equals the corresponding cyclic
annihilator and companion blocks of split polynomials have Jordan form.
-/
theorem exists_jordan_matrix_framework_rcf_companion_charpoly_bridge
    {K : Type u} [Field K]
    (bridge : JordanRCFCompanionCharpolyBridge K)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K)
    (hsplit : A.charpoly.Splits) :
    HasJordanMatrix A :=
  exists_jordan_matrix_framework_rcf_divisibility_bridge
    bridge.toAnnihilatorDivisibilityBridge A hsplit

/--
A square matrix with split characteristic polynomial has Jordan form given a
rational canonical cyclic-block oracle and a proof of Jordan form for companion
blocks of split polynomials.
-/
theorem exists_jordan_matrix_framework_rcf_companion_bridge
    {K : Type u} [Field K]
    (rcfOracle : RationalCanonicalBlockStepOracle.{u, u} K)
    (companionBridge : JordanCompanionBlockBridge K)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K)
    (hsplit : A.charpoly.Splits) :
    HasJordanMatrix A :=
  exists_jordan_matrix_framework_rcf_companion_charpoly_bridge
    (JordanRCFCompanionCharpolyBridge.ofCompanionBridge
      rcfOracle companionBridge)
    A hsplit

/-- Slice data for the dependent Jordan block driver. -/
noncomputable def jordan_block_sliceData
    (K : Type u) [Field K] :
    SquareSliceData K where
  r_sub := fun y_sub x_sub =>
    ∃ data : JordanBlockDriverStepData x_sub, y_sub = data.target
  IsSliceable_sub := fun y_sub =>
    Nonempty (JordanBlockSliceWitness y_sub)
  slice_sub := fun _y_sub hy =>
    let w := Classical.choice hy
    w.slice

/-- Reachability for the dependent Jordan block driver. -/
noncomputable def jordan_block_reach
    (K : Type u) [Field K]
    (oracle : JordanBlockDriverOracle K) :
    ∀ (x_sub : PosSquareUniverse K),
      squareSubtypeμ (x_sub : SquareUniverse K) > squareSubtypeμBase →
        SquareReachType (jordan_block_sliceData K) x_sub := by
  intro x_sub _hgt
  let data := oracle.step x_sub
  let y_sub : PosSquareUniverse K := data.target
  have hySlice : (jordan_block_sliceData K).IsSliceable_sub y_sub := by
    exact ⟨data.witness⟩
  refine ⟨y_sub, hySlice, ?_, ?_⟩
  · refine ⟨data, ?_⟩
    rfl
  · let w := Classical.choice hySlice
    change @Fintype.card w.γ w.fintype_γ < Fintype.card x_sub.1.ι
    have hready : @Fintype.card w.γ w.fintype_γ < Fintype.card y_sub.1.ι :=
      @jordan_block_slice_card_lt K y_sub.1.ι w.β w.γ inferInstance
        y_sub.1.fintype_ι y_sub.1.decEq_ι y_sub.1.linOrder_ι
        w.fintype_β w.decEq_β w.linOrder_β w.fintype_γ w.decEq_γ w.linOrder_γ
        y_sub.1.A w.ready
    change @Fintype.card w.γ w.fintype_γ <
      @Fintype.card x_sub.1.ι x_sub.1.fintype_ι at hready
    exact hready

/-- Proof hooks for the dependent Jordan block driver. -/
noncomputable def jordan_block_proofData
    (K : Type u) [Field K] :
    SquareProofData Jordan_P (jordan_block_sliceData K) where
  transport_sub := by
    intro x_sub y_sub hrel hPy hsplitX
    rcases hrel with ⟨data, hy⟩
    have hsplitB :
        data.B.charpoly.Splits := by
      have hchar : data.B.charpoly = x_sub.1.A.charpoly := by
        rw [data.B_eq]
        exact jordan_similarity_charpoly data.invertible_P
      simpa [hchar] using hsplitX
    have hJordanB : HasJordanMatrix data.B := by
      have hPy' : Jordan_P (SquareUniverse.ofMatrix data.B) := by
        simpa [hy, JordanBlockDriverStepData.target] using hPy
      exact hPy' hsplitB
    exact jordan_transport_similarity data.invertible_P data.B_eq hJordanB
  lift_from_slice_sub := by
    intro y_sub hy hSlice hsplitY
    let w := Classical.choice hy
    have hTail :
        w.slice.A.charpoly.Splits →
          HasJordanMatrix w.slice.A := hSlice
    exact @jordanLiftReady_of_blockStepReady K y_sub.1.ι w.β w.γ inferInstance
      y_sub.1.fintype_ι y_sub.1.decEq_ι y_sub.1.linOrder_ι
      w.fintype_β w.decEq_β w.linOrder_β w.fintype_γ w.decEq_γ w.linOrder_γ
      y_sub.1.A w.ready hTail hsplitY

/-- Dependent block-driver Jordan induction instance. -/
noncomputable def jordan_block_framework_inst
    (K : Type u) [Field K]
    (oracle : JordanBlockDriverOracle K) :
    SquareSubtypeInductionInstance K :=
  mkSquareSubtypeInductionInstance
    Jordan_P
    jordan_base_univ
    (jordan_block_sliceData K)
    (jordan_block_reach K oracle)
    (jordan_block_proofData K)

/--
A uniform Jordan step oracle on nonempty finite ordered index types supplies
the descent, similarity transport, and lifting data for Jordan form of matrices
with split characteristic polynomial.
-/
noncomputable def jordan_strategy_data
    (K : Type u) [Field K]
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        JordanStepOracle K ι) :
    SquareStrategyData K Jordan_P :=
  mkSquareStrategyData
    (jordan_strategy_core K oracle)
    (jordan_strategy_proof K oracle)

/--
The empty-matrix case and a uniform Jordan step oracle on nonempty finite ordered
index types give an induction package for Jordan form of matrices with split
characteristic polynomial.
-/
noncomputable def jordan_framework_inst
    (K : Type u) [Field K]
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        JordanStepOracle K ι) :
    SquareSubtypeInductionInstance K :=
  mkSquareSubtypeInductionInstanceFromStrategy
    Jordan_P
    jordan_base_univ
    (jordan_strategy_data K oracle)

/--
Framework-routed Jordan theorem, conditional on the one-step Jordan oracle.
-/
theorem exists_jordan_matrix_framework
    {K : Type u} [Field K]
    (oracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        JordanStepOracle K κ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K)
    (hsplit : A.charpoly.Splits) :
    HasJordanMatrix A := by
  have hP :
      (jordan_framework_inst K oracle).P (SquareUniverse.ofMatrix A) :=
    SquareSubtypeInductionInstance.prove_for_matrix
      (inst := jordan_framework_inst K oracle) A
  exact hP hsplit

/--
A square matrix with split characteristic polynomial has Jordan form given a
uniform structured head-tail Jordan step oracle on nonempty finite ordered index
types.
-/
theorem exists_jordan_matrix_framework_structured_oracle
    {K : Type u} [Field K]
    (oracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        JordanStructuredStepOracle K κ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K)
    (hsplit : A.charpoly.Splits) :
    HasJordanMatrix A := by
  exact exists_jordan_matrix_framework
    (fun {κ} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ] =>
      (oracle (κ := κ)).toStepOracle)
    A hsplit

/--
A square matrix with split characteristic polynomial has Jordan form given an
oracle that selects a similarity step with a nonempty Jordan head and a
complementary block for every positive-dimensional matrix.
-/
theorem exists_jordan_matrix_framework_block_oracle
    {K : Type u} [Field K]
    (oracle : JordanBlockDriverOracle K)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K)
    (hsplit : A.charpoly.Splits) :
    HasJordanMatrix A := by
  have hP :
      (jordan_block_framework_inst K oracle).P (SquareUniverse.ofMatrix A) :=
    SquareSubtypeInductionInstance.prove_for_matrix
      (inst := jordan_block_framework_inst K oracle) A
  exact hP hsplit

end MatDecompFormal.Instances

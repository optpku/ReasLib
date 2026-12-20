/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.AdjoinVariable.Bundled

/-!
# Divided powers on algebras obtained by adjoining one variable

This file identifies the even and positive-even parts of the bundled odd- and even-variable
extensions with their coefficient models.  The reindexing maps are explicit finite-support
sums.  They transport the coefficient formulas to canonical divided-power structures without
choosing a witness from an existence theorem.
-/

@[expose] public section

open CategoryTheory
open scoped DirectSum

noncomputable section

universe u v

namespace NonnegGradedAlgebra.Adjoin

variable {R : Type u} [CommRing R]

private theorem castPiece_add (A : NonnegGradedAlgebra.{u, v} R)
    {m n : ℕ} (h : m = n) (x y : A.piece m) :
    cast (congrArg A.piece h) (x + y) =
      cast (congrArg A.piece h) x + cast (congrArg A.piece h) y := by
  cases h
  rfl

private theorem castPiece_smul (A : NonnegGradedAlgebra.{u, v} R)
    {m n : ℕ} (h : m = n) (r : R) (x : A.piece m) :
    cast (congrArg A.piece h) (r • x) = r • cast (congrArg A.piece h) x := by
  cases h
  rfl

private theorem castPiece_zero (A : NonnegGradedAlgebra.{u, v} R)
    {m n : ℕ} (h : m = n) : cast (congrArg A.piece h) 0 = 0 := by
  cases h
  rfl

private theorem sum_add_of_add {ι : Type*} {β : ι → Type*}
    [∀ i, AddCommMonoid (β i)] {M : Type*} [AddCommMonoid M]
    (f : ∀ i, β i → M) (hzero : ∀ i, f i 0 = 0)
    (hadd : ∀ i x y, f i (x + y) = f i x + f i y) (x y : Π₀ i, β i) :
    Implementation.sum (x + y) f = Implementation.sum x f + Implementation.sum y f := by
  letI : DecidableEq ι := Classical.decEq ι
  letI : ∀ i (x : β i), Decidable (x ≠ 0) := fun _ x ↦ Classical.propDecidable (x ≠ 0)
  exact DFinsupp.sum_add_index hzero hadd

private theorem sum_smul_of_linear {ι : Type*} {β : ι → Type*}
    [∀ i, AddCommMonoid (β i)] [∀ i, Module R (β i)]
    {M : Type*} [AddCommMonoid M] [Module R M]
    (f : ∀ i, β i → M) (hzero : ∀ i, f i 0 = 0)
    (hsmul : ∀ i (r : R) (x : β i), f i (r • x) = r • f i x) (r : R) (x : Π₀ i, β i) :
    Implementation.sum (r • x) f = r • Implementation.sum x f := by
  letI : DecidableEq ι := Classical.decEq ι
  letI : ∀ i (x : β i), Decidable (x ≠ 0) := fun _ x ↦ Classical.propDecidable (x ≠ 0)
  unfold Implementation.sum
  change (DFinsupp.mapRange (fun _ xi ↦ r • xi) (fun _ ↦ smul_zero r) x).sum f = _
  rw [DFinsupp.sum_mapRange_index hzero, DFinsupp.smul_sum]
  congr 1
  funext i xi
  exact hsmul i r xi

namespace Odd

variable (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ)

/-- Reindex one homogeneous coefficient of an even-degree odd-variable piece into the parity
coefficient model. -/
def evenCoeffTerm (hd : Odd d) (k : ℕ)
    (i : {i : Fin 2 // (i : ℕ) * d ≤ 2 * k})
    (x : A.piece (2 * k - (i : ℕ) * d)) : Coeffs A :=
  if hi : (i : ℕ) = 0 then
    (A.evenHom k <| cast (congrArg A.piece <|
      (congrArg (fun q : ℕ ↦ 2 * k - q * d) hi).trans <|
        (congrArg (fun q : ℕ ↦ 2 * k - q) (Nat.zero_mul d)).trans <|
          Nat.sub_zero (2 * k)) x, 0)
  else
    (0, A.oddHom ((2 * k - d) / 2) <| cast (congrArg A.piece <|
      ((congrArg (fun q : Fin 2 ↦ 2 * k - (q : ℕ) * d)
        (Fin.eq_one_of_ne_zero i.1 fun h ↦ hi (congrArg Fin.val h))).trans <|
          congrArg (fun q : ℕ ↦ 2 * k - q) (Nat.one_mul d)).trans <|
        (Nat.two_mul_div_two_add_one_of_odd <|
          Nat.Even.sub_odd
            (Eq.mp (congrArg (fun q : ℕ ↦ q ≤ 2 * k) <|
              (congrArg (fun q : ℕ ↦ q * d) (congrArg Fin.val <|
                Fin.eq_one_of_ne_zero i.1 fun h ↦ hi (congrArg Fin.val h))).trans <|
                  Nat.one_mul d) i.property)
            (even_two_mul k) hd).symm) x)

private theorem oddCoeffDegree (hd : Odd d) (k : ℕ)
    (i : {i : Fin 2 // (i : ℕ) * d ≤ 2 * k}) (hi : (i : ℕ) ≠ 0) :
    2 * k - (i : ℕ) * d = 2 * ((2 * k - d) / 2) + 1 := by
  have hiOne : (i : ℕ) = 1 := congrArg Fin.val <|
    Fin.eq_one_of_ne_zero i.1 (fun h ↦ hi (congrArg Fin.val h))
  have hdle : d ≤ 2 * k := by simpa only [hiOne, Nat.one_mul] using i.property
  simpa only [hiOne, Nat.one_mul] using
    (Nat.two_mul_div_two_add_one_of_odd (Nat.Even.sub_odd hdle (even_two_mul k) hd)).symm

private theorem evenCoeffTerm_zero (hd : Odd d) (k : ℕ)
    (i : {i : Fin 2 // (i : ℕ) * d ≤ 2 * k}) :
    evenCoeffTerm A d hd k i 0 = 0 := by
  unfold evenCoeffTerm
  split_ifs with hi
  · have hdeg : 2 * k - (i : ℕ) * d = 2 * k := by simp [hi]
    simp [castPiece_zero A hdeg, map_zero]
  · simp [castPiece_zero A (oddCoeffDegree d hd k i hi), map_zero]

private theorem evenCoeffTerm_add (hd : Odd d) (k : ℕ)
    (i : {i : Fin 2 // (i : ℕ) * d ≤ 2 * k}) (x y : A.piece (2 * k - (i : ℕ) * d)) :
    evenCoeffTerm A d hd k i (x + y) =
      evenCoeffTerm A d hd k i x + evenCoeffTerm A d hd k i y := by
  unfold evenCoeffTerm
  split_ifs with hi
  · have hdeg : 2 * k - (i : ℕ) * d = 2 * k := by simp [hi]
    simp [castPiece_add A hdeg, map_add]
  · simp [castPiece_add A (oddCoeffDegree d hd k i hi), map_add]

private theorem evenCoeffTerm_smul (hd : Odd d) (k : ℕ)
    (i : {i : Fin 2 // (i : ℕ) * d ≤ 2 * k}) (r : R) (x : A.piece (2 * k - (i : ℕ) * d)) :
    evenCoeffTerm A d hd k i (r • x) = r • evenCoeffTerm A d hd k i x := by
  unfold evenCoeffTerm
  split_ifs with hi
  · have hdeg : 2 * k - (i : ℕ) * d = 2 * k := by simp [hi]
    simp [castPiece_smul A hdeg, map_smul]
  · simp [castPiece_smul A (oddCoeffDegree d hd k i hi), map_smul]

/-- Insert an odd homogeneous base coefficient as the coefficient of the adjoined variable. -/
def oddCoeffFun (j : ℕ) (x : A.piece (2 * j + 1)) : Piece A d (2 * j + 1 + d) :=
  DFinsupp.single
    ⟨(1 : Fin 2),
      Eq.mp (congrArg (fun q : ℕ ↦ q ≤ 2 * j + 1 + d) (Nat.one_mul d).symm) <|
        Nat.le_add_left d (2 * j + 1)⟩
    (cast (congrArg A.piece <|
      ((Nat.add_sub_cancel_right (2 * j + 1) d).symm.trans <|
        congrArg (fun q : ℕ ↦ 2 * j + 1 + d - q) (Nat.one_mul d).symm)) x)

/-- Insertion of odd coefficients into an odd-variable extension preserves addition. -/
theorem oddCoeffFun_add (j : ℕ)
    (x y : A.piece (2 * j + 1)) :
    oddCoeffFun A d j (x + y) = oddCoeffFun A d j x + oddCoeffFun A d j y := by
  unfold oddCoeffFun
  rw [castPiece_add A (by simp)]
  exact DFinsupp.single_add _ _ _

/-- Insertion of odd coefficients into an odd-variable extension preserves scalar multiplication. -/
theorem oddCoeffFun_smul (j : ℕ) (r : R)
    (x : A.piece (2 * j + 1)) :
    oddCoeffFun A d j (r • x) = r • oddCoeffFun A d j x := by
  unfold oddCoeffFun
  rw [castPiece_smul A (by simp)]
  exact DFinsupp.single_smul _ _

/-- The linear insertion of an odd base coefficient as the variable coefficient. -/
def oddCoeffMap (j : ℕ) : A.piece (2 * j + 1) →ₗ[R] Piece A d (2 * j + 1 + d) where
  toFun := oddCoeffFun A d j
  map_add' := oddCoeffFun_add A d j
  map_smul' := oddCoeffFun_smul A d j

/-- Forget positivity in the odd-variable parity coefficient model. -/
def positiveCoeffsToCoeffs : PositiveCoeffs A →ₗ[R] Coeffs A :=
  (A.evenPositiveToEven.comp (LinearMap.fst R A.evenPositivePart A.oddPart)).prod
    (LinearMap.snd R A.evenPositivePart A.oddPart)

/-- Project an odd-variable parity coefficient family onto its positive-even coefficient model. -/
def coeffsToPositive : Coeffs A →ₗ[R] PositiveCoeffs A :=
  (A.evenToEvenPositive.comp (LinearMap.fst R A.evenPart A.oddPart)).prod
    (LinearMap.snd R A.evenPart A.oddPart)

end Odd

namespace Even

variable (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ)

/-- Reindex one homogeneous coefficient of an even-degree even-variable piece by its divided
monomial exponent. -/
def evenCoeffTerm (hd : Even d) (k : ℕ)
    (i : {i : ℕ // i * d ≤ 2 * k}) (x : A.piece (2 * k - i * d)) : Coeffs A :=
  Finsupp.single i <| A.evenHom ((2 * k - i * d) / 2) <|
    cast (congrArg A.piece <| (Nat.two_mul_div_two_of_even <|
      (Nat.even_sub i.property).mpr <|
        Iff.intro (fun _ ↦ hd.mul_left i) (fun _ ↦ even_two_mul k)).symm) x

private theorem evenCoeffTerm_zero (hd : Even d) (k : ℕ)
    (i : {i : ℕ // i * d ≤ 2 * k}) :
    evenCoeffTerm A d hd k i 0 = 0 := by
  have hdeg : 2 * k - i * d = 2 * ((2 * k - i * d) / 2) :=
    (Nat.two_mul_div_two_of_even <| (Nat.even_sub i.property).mpr
      ⟨fun _ ↦ hd.mul_left i, fun _ ↦ even_two_mul k⟩).symm
  simp [evenCoeffTerm, castPiece_zero A hdeg, Finsupp.single_zero]

private theorem evenCoeffTerm_add (hd : Even d) (k : ℕ)
    (i : {i : ℕ // i * d ≤ 2 * k}) (x y : A.piece (2 * k - i * d)) :
    evenCoeffTerm A d hd k i (x + y) =
      evenCoeffTerm A d hd k i x + evenCoeffTerm A d hd k i y := by
  have hdeg : 2 * k - i * d = 2 * ((2 * k - i * d) / 2) :=
    (Nat.two_mul_div_two_of_even <| (Nat.even_sub i.property).mpr
      ⟨fun _ ↦ hd.mul_left i, fun _ ↦ even_two_mul k⟩).symm
  simp [evenCoeffTerm, castPiece_add A hdeg, Finsupp.single_add]

private theorem evenCoeffTerm_smul (hd : Even d) (k : ℕ)
    (i : {i : ℕ // i * d ≤ 2 * k}) (r : R) (x : A.piece (2 * k - i * d)) :
    evenCoeffTerm A d hd k i (r • x) = r • evenCoeffTerm A d hd k i x := by
  have hdeg : 2 * k - i * d = 2 * ((2 * k - i * d) / 2) :=
    (Nat.two_mul_div_two_of_even <| (Nat.even_sub i.property).mpr
      ⟨fun _ ↦ hd.mul_left i, fun _ ↦ even_two_mul k⟩).symm
  simp [evenCoeffTerm, castPiece_smul A hdeg, Finsupp.single_smul]

/-- Insert an even homogeneous base coefficient at a specified divided-monomial exponent. -/
def evenCoeffFun (i j : ℕ) (x : A.piece (2 * j)) : Piece A d (2 * j + i * d) :=
  DFinsupp.single ⟨i, Nat.le_add_left (i * d) (2 * j)⟩
    (cast (congrArg A.piece (Nat.add_sub_cancel_right (2 * j) (i * d)).symm) x)

/-- Insertion at a fixed divided-monomial exponent preserves addition. -/
theorem evenCoeffFun_add (i j : ℕ) (x y : A.piece (2 * j)) :
    evenCoeffFun A d i j (x + y) = evenCoeffFun A d i j x + evenCoeffFun A d i j y := by
  simp [evenCoeffFun, castPiece_add, DFinsupp.single_add]

/-- Insertion at a fixed divided-monomial exponent preserves scalar multiplication. -/
theorem evenCoeffFun_smul (i j : ℕ) (r : R) (x : A.piece (2 * j)) :
    evenCoeffFun A d i j (r • x) = r • evenCoeffFun A d i j x := by
  simp [evenCoeffFun, castPiece_smul, DFinsupp.single_smul]

/-- The linear insertion at a fixed divided-monomial exponent. -/
def evenCoeffMap (i j : ℕ) : A.piece (2 * j) →ₗ[R] Piece A d (2 * j + i * d) where
  toFun := evenCoeffFun A d i j
  map_add' := evenCoeffFun_add A d i j
  map_smul' := evenCoeffFun_smul A d i j

/-- The linear map forgetting positivity in the even-variable coefficient model. -/
def positiveCoeffsToCoeffs : PositiveCoeffs A →ₗ[R] Coeffs A where
  toFun := PositiveCoeffs.toCoeffs A
  map_add' := PositiveCoeffs.toCoeffs_add A
  map_smul' := PositiveCoeffs.toCoeffs_smul A

/-- Project a full divided-monomial coefficient family onto the positive-even model. -/
def coeffsToPositiveFun (x : Coeffs A) : PositiveCoeffs A :=
  (A.evenToEvenPositive (x 0),
    Finsupp.comapDomain posEmbedding x posEmbedding.injective.injOn)

/-- Projection to positive even-variable coefficients preserves addition. -/
theorem coeffsToPositiveFun_add (x y : Coeffs A) :
    coeffsToPositiveFun A (x + y) = coeffsToPositiveFun A x + coeffsToPositiveFun A y := by
  apply Prod.ext
  · change A.evenToEvenPositive ((x + y) 0) = _
    simp [coeffsToPositiveFun]
  · change Finsupp.comapDomain posEmbedding (x + y) posEmbedding.injective.injOn = _
    exact Finsupp.comapDomain_add_of_injective posEmbedding.injective x y

/-- Projection to positive even-variable coefficients preserves scalar multiplication. -/
theorem coeffsToPositiveFun_smul (r : R) (x : Coeffs A) :
    coeffsToPositiveFun A (r • x) = r • coeffsToPositiveFun A x := by
  apply Prod.ext
  · change A.evenToEvenPositive ((r • x) 0) = _
    simp [coeffsToPositiveFun]
  · apply Finsupp.ext
    intro i
    simp [coeffsToPositiveFun]

/-- The linear projection from full to positive even-variable coefficients. -/
def coeffsToPositive : Coeffs A →ₗ[R] PositiveCoeffs A where
  toFun := coeffsToPositiveFun A
  map_add' := coeffsToPositiveFun_add A
  map_smul' := coeffsToPositiveFun_smul A

namespace DividedMonomials

/-- The canonical half-degree index used to present a positive even degree as
`2 * (halfIndex d + 1)`. -/
def halfIndex (d : ℕ+) : ℕ :=
  (d : ℕ) / 2 - 1

/-- A positive even degree is twice the successor of its canonical half-degree index. -/
theorem two_mul_halfIndex_succ (d : ℕ+) (hd : Even (d : ℕ)) :
    2 * (halfIndex d + 1) = (d : ℕ) := by
  have hdiv : 2 * ((d : ℕ) / 2) = (d : ℕ) := Nat.two_mul_div_two_of_even hd
  have hpos := d.property
  change 2 * ((d : ℕ) / 2 - 1 + 1) = (d : ℕ)
  have hquot : 1 ≤ (d : ℕ) / 2 := by
    by_contra h
    have hz : (d : ℕ) / 2 = 0 := Nat.eq_zero_of_not_pos h
    rw [hz, Nat.mul_zero] at hdiv
    exact (Nat.ne_of_gt hpos) hdiv.symm
  rw [Nat.sub_add_cancel hquot]
  exact hdiv

private theorem transportCoefficient_zero (B : NonnegGradedAlgebra.{u, v} R)
    {e f : ℕ} (h : e = f) (t : DividedMonomials B e) :
    B.pieceCast (congrArg (fun q : ℕ ↦ 0 * q) h) (t.coefficient 0) =
      cast (congrArg B.piece (Nat.zero_mul f).symm) GradedMonoid.GOne.one := by
  cases h
  exact t.coefficient_zero

private theorem transportCoefficient_mul (B : NonnegGradedAlgebra.{u, v} R)
    {e f : ℕ} (h : e = f) (t : DividedMonomials B e) (i j : ℕ) :
    cast (congrArg B.piece (Nat.add_mul i j f).symm)
        (GradedMonoid.GMul.mul
          (B.pieceCast (congrArg (fun q : ℕ ↦ i * q) h) (t.coefficient i))
          (B.pieceCast (congrArg (fun q : ℕ ↦ j * q) h) (t.coefficient j))) =
      Nat.choose (i + j) i •
        B.pieceCast (congrArg (fun q : ℕ ↦ (i + j) * q) h) (t.coefficient (i + j)) := by
  cases h
  exact t.coefficient_mul i j

private theorem transportCoefficient_generator (B : NonnegGradedAlgebra.{u, v} R)
    {e f : ℕ} (h : e = f) (t : DividedMonomials B e) :
    cast (congrArg B.piece (Nat.one_mul f))
        (B.pieceCast (congrArg (fun q : ℕ ↦ 1 * q) h) (t.coefficient 1)) =
      B.pieceCast h t.generator := by
  cases h
  rfl

private theorem pieceCast_symm_cancel (B : NonnegGradedAlgebra.{u, v} R)
    {e f : ℕ} (h : e = f) (x : B.piece f) :
    B.pieceCast h (B.pieceCast h.symm x) = x := by
  cases h
  rfl

end DividedMonomials

end Even

end NonnegGradedAlgebra.Adjoin

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.RingTheory.Localization.Away.Basic
public import ReasLib.GroupTheory.AmalgamatedProduct
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Int.GCD

/-!
# The amalgam decomposition of SL(2, ℤ[1/p])

Inside `SL(2, ℤ[1/p])`, the integral copy of `SL(2, ℤ)` and its
conjugate by `diag(1, p)` intersect in the image of the congruence
subgroup `Γ₀(p)`. For prime `p`, the canonical map from their
amalgamated free product over this intersection is bijective.

Generation is proved using transvections over the localization. For
injectivity, a ping-pong argument on the rational projective line uses
the partition given by whether a line reduces to the horizontal point
modulo `p`.
-/

public section

open scoped MatrixGroups Pointwise
open CongruenceSubgroup ConjAct

namespace Matrix.SpecialLinearGroup

set_option autoImplicit false

/-- The diagonal element with entries `1` and `p` in the general linear group over
`ℤ[1/p]`. -/
private noncomputable def awayDiagonal (p : ℕ) : GL (Fin 2) (Localization.Away (p : ℤ)) :=
  GeneralLinearGroup.mk'' !![1, 0; 0, algebraMap ℤ (Localization.Away (p : ℤ)) p]
    (by simpa [det_fin_two] using
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : ℤ)) (p : ℤ)))

/-- Conjugation by `diag(1, p)` on the determinant-one matrices over `ℤ[1/p]`. -/
private noncomputable def awayDiagonalConj (p : ℕ) :
    SL(2, Localization.Away (p : ℤ)) →* SL(2, Localization.Away (p : ℤ)) where
  toFun g := ⟨toConjAct (awayDiagonal p) • g.val, by
    change det ((awayDiagonal p).val * g.val * (awayDiagonal p)⁻¹.val) = 1
    rw [det_units_conj, g.prop]⟩
  map_one' := Subtype.ext (smul_one _)
  map_mul' g h := Subtype.ext (smul_mul' _ _ _)

/-- The integral copy of `SL(2, ℤ)` in `SL(2, ℤ[1/p])`, given by the range of base change. -/
@[expose] noncomputable def awayIntegralSubgroup (p : ℕ) :
    Subgroup SL(2, Localization.Away (p : ℤ)) :=
  (map (algebraMap ℤ (Localization.Away (p : ℤ)))).range

/-- The image of the integral copy of `SL(2, ℤ)` in `SL(2, ℤ[1/p])` under conjugation by
`diag(1, p)`. -/
noncomputable def awayAdjacentSubgroup (p : ℕ) :
    Subgroup SL(2, Localization.Away (p : ℤ)) :=
  (awayIntegralSubgroup p).map (awayDiagonalConj p)

/-- The image of the integral congruence subgroup `Γ₀(p)` in `SL(2, ℤ[1/p])`. -/
@[expose] noncomputable def awayGamma0Subgroup (p : ℕ) :
    Subgroup SL(2, Localization.Away (p : ℤ)) :=
  (Gamma0 p).map (map (algebraMap ℤ (Localization.Away (p : ℤ))))

private theorem awayDiagonalConj_eq_iff (p : ℕ) (g h : SL(2, Localization.Away (p : ℤ))) :
    awayDiagonalConj p g = h ↔
      (awayDiagonal p).val * g.val = h.val * (awayDiagonal p).val := by
  have hc : (awayDiagonalConj p g).val =
      (awayDiagonal p).val * g.val * ((awayDiagonal p)⁻¹).val := rfl
  constructor
  · intro hEq
    have hm := congrArg (fun A : SL(2, Localization.Away (p : ℤ)) => A.val) hEq
    rw [hc] at hm
    have hMul := congrArg (· * (awayDiagonal p).val) hm
    simpa only [mul_assoc, Units.inv_mul, mul_one] using hMul
  · intro hEq
    apply Subtype.ext
    rw [hc, hEq, mul_assoc, Units.mul_inv, mul_one]

private theorem awayDiagonal_val (p : ℕ) :
    (awayDiagonal p).val = !![1, 0; 0, algebraMap ℤ (Localization.Away (p : ℤ)) p] := rfl

/-- A matrix `g` lies in the diagonal conjugate of the integral image in
`SL(2, ℤ[1/p])` if and only if some integral determinant-one matrix `a` satisfies
`D * a = g * D` after base change, where `D = diag(1, p)`. -/
theorem mem_awayAdjacentSubgroup_iff (p : ℕ) (g : SL(2, Localization.Away (p : ℤ))) :
    g ∈ awayAdjacentSubgroup p ↔
      ∃ a : SL(2, ℤ),
        !![1, 0; 0, algebraMap ℤ (Localization.Away (p : ℤ)) (p : ℤ)] *
            (map (algebraMap ℤ (Localization.Away (p : ℤ))) a).val =
          g.val * !![1, 0; 0, algebraMap ℤ (Localization.Away (p : ℤ)) (p : ℤ)] := by
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, ha⟩
    exact ⟨a, by simpa only [awayDiagonal_val] using (awayDiagonalConj_eq_iff p _ g).mp ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨_, ⟨a, rfl⟩, (awayDiagonalConj_eq_iff p _ g).mpr ?_⟩
    simpa only [awayDiagonal_val] using ha

/-- At any natural level `p`, the image of `Γ₀(p)` is the common edge stabilizer, the
intersection of the integral subgroup and its conjugate by `diag(1, p)`. -/
theorem awayGamma0Subgroup_eq_inf (p : ℕ) :
    awayGamma0Subgroup p = awayIntegralSubgroup p ⊓ awayAdjacentSubgroup p := by
  let f := algebraMap ℤ (Localization.Away (p : ℤ))
  by_cases hp : p = 0
  · subst p
    have hz : (0 : Localization.Away (0 : ℤ)) = 1 :=
      isUnit_zero_iff.mp (by simpa using
        (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (0 : ℤ)) (0 : ℤ)))
    ext g
    have hg : g = 1 := Matrix.SpecialLinearGroup.ext _ _ fun _ _ =>
      eq_of_zero_eq_one hz _ _
    subst g
    exact iff_of_true (Subgroup.one_mem _) (Subgroup.one_mem _)
  have hf : Function.Injective f := IsLocalization.injective _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (show (p : ℤ) ≠ 0 by exact_mod_cast hp))
  ext g
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp ha)
    have hdet := a.prop
    rw [det_fin_two] at hdet
    change a 0 0 * a 1 1 - a 0 1 * a 1 0 = 1 at hdet
    let b : SL(2, ℤ) := ⟨!![a 0 0, (p : ℤ) * a 0 1; k, a 1 1], by
      rw [det_fin_two]
      change a 0 0 * a 1 1 - ((p : ℤ) * a 0 1) * k = 1
      rw [hk] at hdet
      linear_combination hdet⟩
    refine ⟨⟨a, rfl⟩, ⟨map f b, ⟨b, rfl⟩, (awayDiagonalConj_eq_iff _ _ _).mpr ?_⟩⟩
    rw [awayDiagonal_val, map_apply_coe, map_apply_coe]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, b, hk, mul_comm]
  · rintro ⟨⟨a, rfl⟩, ⟨_, ⟨b, rfl⟩, hb⟩⟩
    have he := (awayDiagonalConj_eq_iff _ _ _).mp hb
    rw [awayDiagonal_val, map_apply_coe, map_apply_coe] at he
    have hc := congrArg (fun m : Matrix (Fin 2) (Fin 2) (Localization.Away (p : ℤ)) =>
      m 1 0) he
    refine ⟨a, Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      ⟨b 1 0, hf ?_⟩), rfl⟩
    simpa [Matrix.mul_apply, Fin.sum_univ_two, map_mul] using hc.symm

private abbrev AwayRing (p : ℕ) := Localization.Away (p : ℤ)

private noncomputable def awayRat (p : ℕ) (hp : p ≠ 0) : AwayRing p →+* ℚ :=
  IsLocalization.Away.lift (p : ℤ) (g := Int.castRingHom ℚ)
    (by apply isUnit_iff_ne_zero.mpr; change (↑(p : ℤ) : ℚ) ≠ 0; exact_mod_cast hp)

@[simp] private theorem awayRat_int (p : ℕ) (hp : p ≠ 0) (n : ℤ) :
    awayRat p hp (algebraMap ℤ (AwayRing p) n) = (n : ℚ) :=
  IsLocalization.Away.lift_eq _ _ _

private theorem awayRat_injective (p : ℕ) (hp : p ≠ 0) :
    Function.Injective (awayRat p hp) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (S := AwayRing p) (p : ℤ) x
  have haz := congrArg (awayRat p hp) ha
  simp [hx] at haz
  have ha0 : a = 0 := by exact_mod_cast haz.symm
  rw [ha0, map_zero] at ha
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := AwayRing p) (p : ℤ)).pow n
  exact hu.mul_left_cancel (by simpa [mul_comm] using ha)

private theorem awayRat_map_injective (p : ℕ) (hp : p ≠ 0) :
    Function.Injective (map (n := Fin 2) (awayRat p hp)) := by
  intro a b h
  ext i j
  apply awayRat_injective p hp
  exact congrArg (fun q : SL(2, ℚ) => q i j) h

@[simp] private theorem awayRat_entry (p : ℕ) (hp : p ≠ 0) (g : SL(2, AwayRing p))
    (i j : Fin 2) :
    map (awayRat p hp) g i j = awayRat p hp (g i j) := rfl

private theorem det_entries {R : Type*} [CommRing R] (g : SL(2, R)) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  simpa only [det_fin_two] using g.prop

private noncomputable def awayDiagonalSL (p : ℕ) : SL(2, AwayRing p) :=
  let f := map (n := Fin 2) (algebraMap ℤ (AwayRing p))
  awayDiagonalConj p (f ModularGroup.S) * (f ModularGroup.S)⁻¹

private theorem awayDiagonalSL_mem (p : ℕ) :
    awayDiagonalSL p ∈ awayIntegralSubgroup p ⊔ awayAdjacentSubgroup p := by
  have hl : awayIntegralSubgroup p ≤ awayIntegralSubgroup p ⊔ awayAdjacentSubgroup p := le_sup_left
  have hr : awayAdjacentSubgroup p ≤ awayIntegralSubgroup p ⊔ awayAdjacentSubgroup p := le_sup_right
  exact Subgroup.mul_mem _ (hr ⟨_, ⟨ModularGroup.S, rfl⟩, rfl⟩)
    (hl (Subgroup.inv_mem _ ⟨ModularGroup.S, rfl⟩))

private theorem adj_entries (p : ℕ) (hp : p ≠ 0) (g : SL(2, ℤ)) :
    let q := map (awayRat p hp) (awayDiagonalConj p (map (algebraMap ℤ (AwayRing p)) g))
    q.val = !![(g 0 0 : ℚ), (g 0 1 : ℚ) / p; (p : ℚ) * (g 1 0 : ℚ), (g 1 1 : ℚ)] := by
  dsimp only
  let a := map (algebraMap ℤ (AwayRing p)) g
  have he := (awayDiagonalConj_eq_iff p a (awayDiagonalConj p a)).mp rfl
  dsimp only [a] at he
  rw [awayDiagonal_val, map_apply_coe] at he
  have hq := congrArg (RingHom.mapMatrix (awayRat p hp)) he
  simp only [map_mul] at hq
  have hn : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  ext i j
  have h := Matrix.ext_iff.mpr hq i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [Matrix.mul_apply, Fin.sum_univ_two, RingHom.mapMatrix_apply, Matrix.map_apply] at h ⊢
  · exact h.symm
  · exact (eq_div_iff hn).mpr h.symm
  · exact h.symm
  · rw [mul_comm (p : ℚ)] at h
    exact (mul_right_cancel₀ hn h).symm

private theorem awayDiagonalSL_rat (p : ℕ) (hp : p ≠ 0) :
    map (awayRat p hp) (awayDiagonalSL p) = diag2 (p : ℚ)⁻¹
      (inv_ne_zero (by exact_mod_cast hp)) := by
  apply Subtype.ext
  dsimp only [awayDiagonalSL]
  rw [map_mul, coe_mul, adj_entries, map_inv, coe_inv, diag2_coe']
  have hs : (map (awayRat p hp) (map (algebraMap ℤ (AwayRing p)) ModularGroup.S)).val =
      !![(0 : ℚ), -1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [awayRat_entry, map_apply_coe, ModularGroup.coe_S]
  rw [hs, adjugate_fin_two]
  simp [ModularGroup.coe_S, div_eq_mul_inv]

/-- The determinant-one diagonal matrix with entries a nonzero rational and its inverse. -/
private noncomputable def rationalDiagonal : ℚˣ →* SL(2, ℚ) where
  toFun u := diag2 u u.ne_zero
  map_one' := by
    apply Subtype.ext
    rw [diag2_coe']
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := by
    apply Subtype.ext
    rw [coe_mul, diag2_coe', diag2_coe', diag2_coe']
    simp [mul_comm]

private theorem awayDiagonal_pow_rat (p : ℕ) (hp : p ≠ 0) (e : ℤ) :
    (map (awayRat p hp) ((awayDiagonalSL p)⁻¹ ^ e)).val =
      !![(p : ℚ) ^ e, 0; 0, ((p : ℚ) ^ e)⁻¹] := by
  have hnp : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  rw [map_zpow, map_inv, awayDiagonalSL_rat, diag2_inv]
  simp only [inv_inv]
  change (rationalDiagonal (Units.mk0 (p : ℚ) hnp) ^ e).val = _
  rw [← map_zpow]
  let u := Units.mk0 (p : ℚ) hnp ^ e
  change (diag2 (u : ℚ) u.ne_zero).val = _
  rw [diag2_coe']
  simp [u]

private theorem transvection_mem_awaySup (p : ℕ) (hp : p ≠ 0) (x : AwayRing p) :
    transvection (i := (0 : Fin 2)) (j := 1) zero_ne_one x ∈
      awayIntegralSubgroup p ⊔ awayAdjacentSubgroup p := by
  let H := awayIntegralSubgroup p ⊔ awayAdjacentSubgroup p
  let s := algebraMap ℤ (AwayRing p)
  let q := awayRat p hp
  let D := awayDiagonalSL p
  have hD : D ∈ H := awayDiagonalSL_mem p
  have hl : awayIntegralSubgroup p ≤ H := le_sup_left
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (S := AwayRing p) (p : ℤ) x
  have hh : q x * (p : ℚ) ^ n = (a : ℚ) := by
    simpa [q, s] using congrArg q ha
  let t := map s (ModularGroup.T ^ (a * (p : ℤ) ^ n))
  have ht : t ∈ H := hl ⟨_, rfl⟩
  have hprod : D ^ n * t * (D⁻¹ ^ n) ∈ H :=
    H.mul_mem (H.mul_mem (H.pow_mem hD _) ht) (H.pow_mem (H.inv_mem hD) _)
  convert hprod using 1
  apply awayRat_map_injective p hp
  apply Subtype.ext
  have htq : (map q t).val = !![1, (a : ℚ) * (p : ℚ) ^ n; 0, 1] := by
    dsimp [t]
    rw [map_apply_coe, map_apply_coe, ModularGroup.coe_T_zpow]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [RingHom.mapMatrix_apply, Matrix.map_apply, q, s]
  have hdpos : (map q (D⁻¹ ^ n)).val =
      !![(p : ℚ) ^ n, 0; 0, ((p : ℚ) ^ n)⁻¹] := by
    simpa [q, D] using awayDiagonal_pow_rat p hp (n : ℤ)
  have hdneg : (map q (D ^ n)).val =
      !![((p : ℚ) ^ n)⁻¹, 0; 0, (p : ℚ) ^ n] := by
    have hh' := awayDiagonal_pow_rat p hp (- (n : ℤ))
    simpa [q, D, zpow_neg, inv_pow] using hh'
  rw [map_mul, map_mul, coe_mul, coe_mul, hdpos, hdneg, htq]
  rw [map_apply_coe, transvection_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single,
      RingHom.mapMatrix_apply, Matrix.map_apply, hpq]
  field_simp [hpq]
  exact hh

private theorem away_sup_eq_top (p : ℕ) (hp : p.Prime) :
    awayIntegralSubgroup p ⊔ awayAdjacentSubgroup p = ⊤ := by
  let H := awayIntegralSubgroup p ⊔ awayAdjacentSubgroup p
  let s := algebraMap ℤ (AwayRing p)
  let q := awayRat p hp.ne_zero
  let D := awayDiagonalSL p
  have hD : D ∈ H := awayDiagonalSL_mem p
  have hl : awayIntegralSubgroup p ≤ H := le_sup_left
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  apply top_unique
  intro g _
  -- Clear a common denominator before reducing the first column by Bézout.
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers (p : ℤ)) (fun ij : Fin 2 × Fin 2 => g ij.1 ij.2)
  obtain ⟨n, hn⟩ := m.property
  have hclear (i j : Fin 2) : ∃ z : ℤ, (p : ℚ) ^ n * map q g i j = z := by
    obtain ⟨z, hz⟩ := hm (i, j)
    have he := congrArg q hz
    change s z = _ at hz
    refine ⟨z, ?_⟩
    simpa [q, s, Algebra.smul_def, ← hn] using he.symm
  obtain ⟨a, ha⟩ := hclear 0 0
  obtain ⟨b, hb⟩ := hclear 0 1
  obtain ⟨c, hc⟩ := hclear 1 0
  obtain ⟨d, hd⟩ := hclear 1 1
  have hdet : a * d - b * c = ((p ^ (n + n) : ℕ) : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← ha, ← hb, ← hc, ← hd, pow_add]
    linear_combination (p : ℚ) ^ n * (p : ℚ) ^ n * det_entries (map q g)
  have hdiv : Int.gcd a c ∣ p ^ (n + n) := by
    rw [← Int.natCast_dvd_natCast, ← hdet]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left ..) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right ..) _)
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  have hgcd : 0 < Int.gcd a c := hk ▸ Nat.pow_pos hp.pos
  obtain ⟨a', c', hcop, ha', hc'⟩ := Int.exists_gcd_one hgcd
  have hbez := Int.gcd_eq_gcd_ab a' c'
  rw [hcop, Nat.cast_one] at hbez
  let u : SL(2, ℤ) := ⟨!![Int.gcdA a' c', Int.gcdB a' c'; -c', a'], by
    rw [det_fin_two]
    change Int.gcdA a' c' * a' - Int.gcdB a' c' * -c' = 1
    linear_combination -hbez⟩
  let U := map s u
  have hU : U ∈ H := hl ⟨u, rfl⟩
  have hUq : (map q U).val =
      !![(Int.gcdA a' c' : ℚ), (Int.gcdB a' c' : ℚ); -(c' : ℚ), (a' : ℚ)] := by
    dsimp only [U]
    rw [map_apply_coe, map_apply_coe]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [RingHom.mapMatrix_apply, Matrix.map_apply, u, q, s]
  have haQ : (a : ℚ) = (a' : ℚ) * (p : ℚ) ^ k := by
    rw [hk] at ha'
    exact_mod_cast ha'
  have hcQ : (c : ℚ) = (c' : ℚ) * (p : ℚ) ^ k := by
    rw [hk] at hc'
    exact_mod_cast hc'
  have hfirst : map q (U * g) 0 0 = (p : ℚ) ^ ((k : ℤ) - n) := by
    rw [zpow_natCast_sub_natCast₀ hpq]
    apply (eq_div_iff (pow_ne_zero n hpq)).mpr
    have hbezQ : (1 : ℚ) = (a' : ℚ) * Int.gcdA a' c' + (c' : ℚ) * Int.gcdB a' c' := by
      exact_mod_cast hbez
    change (map q (U * g)).val 0 0 * (p : ℚ) ^ n = _
    rw [map_mul, coe_mul, hUq]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one]
    linear_combination Int.gcdA a' c' * (ha.trans haQ) +
      Int.gcdB a' c' * (hc.trans hcQ) - (p : ℚ) ^ k * hbezQ
  have hsecond : map q (U * g) 1 0 = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero n hpq)
    change (map q (U * g)).val 1 0 * (p : ℚ) ^ n = _
    rw [zero_mul, map_mul, coe_mul, hUq]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one]
    linear_combination -(c' : ℚ) * (ha.trans haQ) + (a' : ℚ) * (hc.trans hcQ)
  -- A diagonal power then brings the first column to (1, 0).
  let e : ℤ := (n : ℤ) - k
  let E := D⁻¹ ^ e
  let w := E * (U * g)
  have hE : E ∈ H := H.zpow_mem (H.inv_mem hD) _
  have hEq : (map q E).val = !![(p : ℚ) ^ e, 0; 0, ((p : ℚ) ^ e)⁻¹] :=
    awayDiagonal_pow_rat p hp.ne_zero e
  have hw₀ : map q w 0 0 = 1 := by
    change (map q (E * (U * g))).val 0 0 = 1
    rw [map_mul, coe_mul, hEq]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one, zero_mul, add_zero]
    change (p : ℚ) ^ e * map q (U * g) 0 0 = 1
    rw [hfirst, ← zpow_add₀ hpq]
    have : e + ((k : ℤ) - n) = 0 := by dsimp [e]; ring
    simp [this]
  have hw₁ : map q w 1 0 = 0 := by
    change (map q (E * (U * g))).val 1 0 = 0
    rw [map_mul, coe_mul, hEq]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one, zero_mul, zero_add]
    change ((p : ℚ) ^ e)⁻¹ * map q (U * g) 1 0 = 0
    rw [hsecond, mul_zero]
  have hw₂ : map q w 1 1 = 1 := by simpa [hw₀, hw₁] using det_entries (map q w)
  have hw : w = transvection (i := (0 : Fin 2)) (j := 1) zero_ne_one (w 0 1) := by
    apply awayRat_map_injective p hp.ne_zero
    apply Subtype.ext
    rw [map_apply_coe (g := transvection _ _), transvection_coe]
    ext i j
    fin_cases i <;> fin_cases j
    · change map q w 0 0 = _
      rw [hw₀]
      simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.single]
    · simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.single]
    · change map q w 1 0 = _
      rw [hw₁]
      simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.single]
    · change map q w 1 1 = _
      rw [hw₂]
      simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.single]
  have hwmem : w ∈ H := hw ▸ transvection_mem_awaySup p hp.ne_zero _
  have hUw : U * g ∈ H := (H.mul_mem_cancel_left hE).mp hwmem
  exact (H.mul_mem_cancel_left hU).mp hUw


open scoped LinearAlgebra.Projectivization

private abbrev RationalLine := ℙ ℚ (Fin 2 → ℚ)

private def integralPair (x y : ℤ) : Fin 2 → ℚ := ![(x : ℚ), (y : ℚ)]

/-- A rational line represented by the given integral coordinates. -/
private def represents (x y : ℤ) (L : RationalLine) : Prop :=
  ∃ hv : integralPair x y ≠ 0, Projectivization.mk ℚ (integralPair x y) hv = L

private theorem integralPair_ne_zero {x y : ℤ} (h : x ≠ 0 ∨ y ≠ 0) :
    integralPair x y ≠ 0 := by
  intro he
  rcases h with hx | hy
  · apply hx
    have h0 := congrFun he (0 : Fin 2)
    change (x : ℚ) = 0 at h0
    exact_mod_cast h0
  · apply hy
    have h1 := congrFun he (1 : Fin 2)
    change (y : ℚ) = 0 at h1
    exact_mod_cast h1

private theorem represents_of_smul {x y : ℤ} {v : Fin 2 → ℚ} (hv : v ≠ 0)
    {t : ℚ} (ht : t ≠ 0) (he : t • v = integralPair x y) :
    represents x y (Projectivization.mk ℚ v hv) := by
  have hxy : integralPair x y ≠ 0 := he ▸ smul_ne_zero ht hv
  exact ⟨hxy, (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).mpr ⟨t, he⟩⟩

private theorem primitive_represents (L : RationalLine) :
    ∃ x y : ℤ, Int.gcd x y = 1 ∧ represents x y L := by
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) L.rep
  obtain ⟨a, ha⟩ := hs 0
  obtain ⟨b, hb⟩ := hs 1
  have hsa : (a : ℚ) = (s.val : ℚ) * L.rep 0 := by
    simpa [Algebra.algebraMap_eq_smul_one, Pi.smul_apply, zsmul_eq_mul] using ha
  have hsb : (b : ℚ) = (s.val : ℚ) * L.rep 1 := by
    simpa [Algebra.algebraMap_eq_smul_one, Pi.smul_apply, zsmul_eq_mul] using hb
  have hsQ : (s.val : ℚ) ≠ 0 := by
    exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp s.property)
  have hpos : 0 < Int.gcd a b := by
    apply Nat.pos_of_ne_zero
    intro hg
    have ha0 := Int.gcd_dvd_left a b
    have hb0 := Int.gcd_dvd_right a b
    simp [hg] at ha0 hb0
    apply Projectivization.rep_nonzero L
    ext i
    fin_cases i
    · exact (mul_eq_zero.mp (by simpa [ha0] using hsa.symm)).resolve_left hsQ
    · exact (mul_eq_zero.mp (by simpa [hb0] using hsb.symm)).resolve_left hsQ
  obtain ⟨x, y, hxy, hx, hy⟩ := Int.exists_gcd_one hpos
  have hgQ : ((Int.gcd a b : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  refine ⟨x, y, hxy, ?_⟩
  rw [← Projectivization.mk_rep L]
  apply represents_of_smul (t := (s.val : ℚ) / (Int.gcd a b : ℚ))
    _ (div_ne_zero hsQ hgQ)
  have hxQ : (a : ℚ) = (x : ℚ) * (Int.gcd a b : ℚ) := by exact_mod_cast hx
  have hyQ : (b : ℚ) = (y : ℚ) * (Int.gcd a b : ℚ) := by exact_mod_cast hy
  ext i
  fin_cases i
  · change ((s.val : ℚ) / (Int.gcd a b : ℚ)) * L.rep 0 = (x : ℚ)
    rw [div_mul_eq_mul_div, ← hsa, hxQ, mul_div_cancel_right₀ _ hgQ]
  · change ((s.val : ℚ) / (Int.gcd a b : ℚ)) * L.rep 1 = (y : ℚ)
    rw [div_mul_eq_mul_div, ← hsb, hyQ, mul_div_cancel_right₀ _ hgQ]

/-- The lines whose integral coordinates can be chosen to reduce to the horizontal point. -/
private def horizontalLines (p : ℕ) : Set RationalLine :=
  {L | ∃ x y : ℤ, represents x y L ∧ (x : ZMod p) ≠ 0 ∧ (y : ZMod p) = 0}

private theorem represents_cross {L : RationalLine} {x y a b : ℤ}
    (hxy : represents x y L) (hab : represents a b L) :
    x * b = y * a := by
  obtain ⟨hx, hLx⟩ := hxy
  obtain ⟨ha, hLa⟩ := hab
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).mp (hLx.trans hLa.symm)
  have h0 := congrFun ht (0 : Fin 2)
  have h1 := congrFun ht (1 : Fin 2)
  change t * (a : ℚ) = (x : ℚ) at h0
  change t * (b : ℚ) = (y : ℚ) at h1
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [← h0, ← h1]
  ring

private theorem outside_horizontal {p : ℕ} [Fact p.Prime] {L : RationalLine} {x y : ℤ}
    (hxy : represents x y L) (hy : (y : ZMod p) ≠ 0) : L ∉ horizontalLines p := by
  rintro ⟨a, b, hab, ha, hb⟩
  have hcross := congrArg (Int.castRingHom (ZMod p)) (represents_cross hxy hab)
  apply mul_ne_zero hy ha
  simpa [hb] using hcross.symm

private theorem outside_horizontal_rep {p : ℕ} [Fact p.Prime] {L : RationalLine}
    (hL : L ∉ horizontalLines p) : ∃ x y : ℤ, represents x y L ∧ (y : ZMod p) ≠ 0 := by
  obtain ⟨x, y, hgcd, hxy⟩ := primitive_represents L
  refine ⟨x, y, hxy, ?_⟩
  intro hy
  have hbez := Int.gcd_eq_gcd_ab x y
  rw [hgcd, Nat.cast_one] at hbez
  have hx : (x : ZMod p) ≠ 0 := by
    intro hx
    have he := congrArg (Int.castRingHom (ZMod p)) hbez
    simp [hx, hy] at he
  exact hL ⟨x, y, hxy, hx, hy⟩

private theorem represents_smul {g : SL(2, ℚ)} {L : RationalLine} {x y a b : ℤ}
    (hxy : represents x y L) {t : ℚ} (ht : t ≠ 0)
    (h0 : t * (g 0 0 * x + g 0 1 * y) = (a : ℚ))
    (h1 : t * (g 1 0 * x + g 1 1 * y) = (b : ℚ)) :
    represents a b (g • L) := by
  obtain ⟨hv, rfl⟩ := hxy
  rw [Projectivization.smul_mk]
  apply represents_of_smul _ ht
  ext i
  fin_cases i
  · simpa [SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      integralPair] using h0
  · simpa [SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      integralPair] using h1

private theorem rational_integral_entry (p : ℕ) (hp : p ≠ 0) (g : SL(2, ℤ)) (i j : Fin 2) :
    map (awayRat p hp) (map (algebraMap ℤ (AwayRing p)) g) i j = (g i j : ℚ) :=
  awayRat_int p hp _

private theorem integral_mem_inf {p : ℕ} (hp : p ≠ 0) (g : SL(2, ℤ)) :
    map (algebraMap ℤ (AwayRing p)) g ∈ awayIntegralSubgroup p ⊓ awayAdjacentSubgroup p ↔
      (g 1 0 : ZMod p) = 0 := by
  rw [← awayGamma0Subgroup_eq_inf]
  constructor
  · rintro ⟨a, ha, he⟩
    have hga : a = g := by
      ext i j
      have heq := congrArg (fun t : SL(2, AwayRing p) => map (awayRat p hp) t i j) he
      exact_mod_cast (by simpa only [rational_integral_entry] using heq :
        (a i j : ℚ) = (g i j : ℚ))
    exact Gamma0_mem.mp (hga ▸ ha)
  · intro hg
    exact ⟨g, Gamma0_mem.mpr hg, rfl⟩

private theorem adjacent_mem_inf {p : ℕ} (hp : p ≠ 0) (g : SL(2, ℤ)) :
    awayDiagonalConj p (map (algebraMap ℤ (AwayRing p)) g) ∈
      awayIntegralSubgroup p ⊓ awayAdjacentSubgroup p ↔ (g 0 1 : ZMod p) = 0 := by
  let f := algebraMap ℤ (AwayRing p)
  let q := awayRat p hp
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨⟨a, ha⟩, _⟩
    have he := congrArg (fun t : SL(2, AwayRing p) => (map q t).val 0 1) ha
    rw [adj_entries] at he
    change map q (map f a) 0 1 = (g 0 1 : ℚ) / p at he
    rw [rational_integral_entry] at he
    refine ⟨a 0 1, ?_⟩
    have he' := (eq_div_iff hpq).mp he
    rw [mul_comm] at he'
    exact_mod_cast he'.symm
  · rintro ⟨b, hb⟩
    have hd := det_entries g
    let a : SL(2, ℤ) := ⟨!![g 0 0, b; (p : ℤ) * g 1 0, g 1 1], by
      rw [det_fin_two]
      change g 0 0 * g 1 1 - b * ((p : ℤ) * g 1 0) = 1
      rw [hb] at hd
      linear_combination hd⟩
    refine ⟨⟨a, ?_⟩, ⟨_, ⟨g, rfl⟩, rfl⟩⟩
    apply awayRat_map_injective p hp
    apply Subtype.ext
    rw [adj_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> change map q (map f a) _ _ = _
    all_goals rw [rational_integral_entry]
    all_goals try rfl
    · change (b : ℚ) = (g 0 1 : ℚ) / p
      have he : (g 0 1 : ℚ) = (p : ℚ) * (b : ℚ) := by exact_mod_cast hb
      rw [he, mul_comm, mul_div_cancel_right₀ _ hpq]
    · change (↑((p : ℤ) * g 1 0) : ℚ) = _
      push_cast
      rfl

private theorem integral_action_horizontal {p : ℕ} [Fact p.Prime] (hp : p ≠ 0)
    (g : SL(2, ℤ)) {L : RationalLine} (hL : L ∈ horizontalLines p) :
    (map (awayRat p hp) (map (algebraMap ℤ (AwayRing p)) g) • L ∈ horizontalLines p) ↔
      (g 1 0 : ZMod p) = 0 := by
  obtain ⟨x, y, hxy, hx, hy⟩ := hL
  let a := g 0 0 * x + g 0 1 * y
  let b := g 1 0 * x + g 1 1 * y
  have ha : (a : ZMod p) = (g 0 0 : ZMod p) * x := by simp [a, hy]
  have hb : (b : ZMod p) = (g 1 0 : ZMod p) * x := by simp [b, hy]
  have hrep : represents a b (map (awayRat p hp) (map (algebraMap ℤ (AwayRing p)) g) • L) := by
    apply represents_smul hxy (t := 1) one_ne_zero
    · simp [a]
    · simp [b]
  constructor
  · intro h
    by_contra hne
    exact outside_horizontal hrep (by rw [hb]; exact mul_ne_zero hne hx) h
  · intro h
    have hd := congrArg (Int.castRingHom (ZMod p)) (det_entries g)
    have hg : (g 0 0 : ZMod p) ≠ 0 := by
      intro hz
      simp [hz, h] at hd
    exact ⟨a, b, hrep, by rw [ha]; exact mul_ne_zero hg hx, by simp [hb, h]⟩

private theorem adjacent_action_horizontal {p : ℕ} [Fact p.Prime] (hp : p ≠ 0)
    (g : SL(2, ℤ)) {L : RationalLine} (hL : L ∉ horizontalLines p) :
    (map (awayRat p hp) (awayDiagonalConj p (map (algebraMap ℤ (AwayRing p)) g)) • L ∈
      horizontalLines p) ↔ (g 0 1 : ZMod p) ≠ 0 := by
  -- In the coordinates before diagonal conjugation the line is represented by (p*x, y).
  obtain ⟨x, y, hxy, hy⟩ := outside_horizontal_rep hL
  let q := map (awayRat p hp) (awayDiagonalConj p (map (algebraMap ℤ (AwayRing p)) g))
  have hq := adj_entries p hp g
  have h00 : q 0 0 = (g 0 0 : ℚ) := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℚ => m 0 0) hq
  have h01 : q 0 1 = (g 0 1 : ℚ) / p := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℚ => m 0 1) hq
  have h10 : q 1 0 = (p : ℚ) * (g 1 0 : ℚ) := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℚ => m 1 0) hq
  have h11 : q 1 1 = (g 1 1 : ℚ) := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℚ => m 1 1) hq
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have hpz : (p : ZMod p) = 0 := ZMod.natCast_self p
  change q • L ∈ horizontalLines p ↔ _
  constructor
  · intro h hz
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hkQ : (g 0 1 : ℚ) = (p : ℚ) * (k : ℚ) := by exact_mod_cast hk
    let a := g 0 0 * x + k * y
    let b := (p : ℤ) * g 1 0 * x + g 1 1 * y
    have hrep : represents a b (q • L) := by
      apply represents_smul hxy (t := 1) one_ne_zero
      · simp [h00, h01, hkQ, mul_comm (p : ℚ) (k : ℚ), hpq, a]
      · simp [h10, h11, b]
    have hg : (g 1 1 : ZMod p) ≠ 0 := by
      intro hg
      have hd := congrArg (Int.castRingHom (ZMod p)) (det_entries g)
      simp [hz, hg] at hd
    apply outside_horizontal hrep _ h
    simpa [b, hpz] using mul_ne_zero hg hy
  · intro hb
    let a := (p : ℤ) * (g 0 0 * x) + g 0 1 * y
    let b := (p : ℤ) * ((p : ℤ) * g 1 0 * x + g 1 1 * y)
    have hrep : represents a b (q • L) := by
      apply represents_smul hxy (t := (p : ℚ)) hpq
      · simp only [h00, h01, a, Int.cast_add, Int.cast_mul, Int.cast_natCast]
        field_simp [hpq]
      · simp only [h10, h11, b, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    exact ⟨a, b, hrep, by simpa [a, hpz] using mul_ne_zero hb hy, by simp [b]⟩

private theorem away_pingPong (p : ℕ) [hprime : Fact p.Prime] :
    Function.Injective (Subgroup.amalgamatedProductComparison (awayIntegralSubgroup p)
      (awayAdjacentSubgroup p)) := by
  let hp := hprime.out.ne_zero
  let f := map (n := Fin 2) (algebraMap ℤ (AwayRing p))
  let I := awayIntegralSubgroup p
  let J := awayAdjacentSubgroup p
  let H := I ⊓ J
  let X := horizontalLines p
  let q := map (n := Fin 2) (awayRat p hp)
  let action := MulAction.compHom RationalLine q
  have hSa : f ModularGroup.S ∈ I := ⟨_, rfl⟩
  have hSj : awayDiagonalConj p (f ModularGroup.S) ∈ J := ⟨_, hSa, rfl⟩
  have hSnA : f ModularGroup.S ∉ H := by
    intro h
    have he := (integral_mem_inf hp ModularGroup.S).mp h
    change ((1 : ℤ) : ZMod p) = 0 at he
    simp at he
  have hSnJ : awayDiagonalConj p (f ModularGroup.S) ∉ H := by
    intro h
    have he := (adjacent_mem_inf hp ModularGroup.S).mp h
    change ((-1 : ℤ) : ZMod p) = 0 at he
    simp at he
  have hproperI : H < I := lt_of_le_of_ne inf_le_left (fun he => hSnA (he ▸ hSa))
  have hproperJ : H < J := lt_of_le_of_ne inf_le_right (fun he => hSnJ (he ▸ hSj))
  -- These columns reduce to three distinct lines, even over the two-element field.
  have hindex : H.relIndex I ≠ 2 := by
    intro hi
    let a : I := ⟨f ModularGroup.S, hSa⟩
    let b : I := ⟨f (ModularGroup.T * ModularGroup.S), ⟨_, rfl⟩⟩
    have hna : a⁻¹ ∉ H.subgroupOf I := fun h => hSnA (H.inv_mem_iff.mp h)
    have hnb : b ∉ H.subgroupOf I := by
      intro h
      have he := (integral_mem_inf hp (ModularGroup.T * ModularGroup.S)).mp h
      change ((1 : ℤ) : ZMod p) = 0 at he
      simp at he
    have hab := (Subgroup.mul_mem_iff_of_index_two hi (a := a⁻¹) (b := b)).mpr
      ⟨fun h => (hna h).elim, fun h => (hnb h).elim⟩
    change (f ModularGroup.S)⁻¹ * f (ModularGroup.T * ModularGroup.S) ∈ H at hab
    rw [← map_inv, ← map_mul] at hab
    have he := (integral_mem_inf hp (ModularGroup.S⁻¹ * (ModularGroup.T * ModularGroup.S))).mp hab
    change ((-1 : ℤ) : ZMod p) = 0 at he
    simp at he
  have hX : X.Nonempty := by
    have hv := integralPair_ne_zero (x := 1) (y := 0) (Or.inl one_ne_zero)
    exact ⟨_, 1, 0, ⟨hv, rfl⟩, by simp, by simp⟩
  have hY : (Xᶜ).Nonempty := by
    have hv := integralPair_ne_zero (x := 0) (y := 1) (Or.inr one_ne_zero)
    exact ⟨_, outside_horizontal (x := 0) (y := 1) ⟨hv, rfl⟩ (by simp)⟩
  refine @Subgroup.amalgamatedProduct.comparison_injective_of_pingPong
    (SL(2, AwayRing p)) RationalLine _ action I J hproperI hproperJ
    (fun h => hindex h.1) X Xᶜ hX hY disjoint_compl_right ?_ ?_ ?_ ?_
  · rintro ⟨_, ⟨g, rfl⟩⟩ hg _ ⟨L, hL, rfl⟩
    have hgn : (g 1 0 : ZMod p) ≠ 0 := fun h => hg ((integral_mem_inf hp g).mpr h)
    exact fun h => hgn ((integral_action_horizontal hp g hL).mp h)
  · rintro ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩⟩ hg _ ⟨L, hL, rfl⟩
    have hgn : (g 0 1 : ZMod p) ≠ 0 := fun h => hg ((adjacent_mem_inf hp g).mpr h)
    exact (adjacent_action_horizontal hp g hL).mpr hgn
  · rintro ⟨_, hp₁, hp₂⟩ _ ⟨L, hL, rfl⟩
    obtain ⟨g, rfl⟩ := hp₁
    exact (integral_action_horizontal hp g hL).mpr ((integral_mem_inf hp g).mp ⟨⟨g, rfl⟩, hp₂⟩)
  · rintro ⟨_, hp₁, hp₂⟩ _ ⟨L, hL, rfl⟩
    obtain ⟨_, ⟨g, rfl⟩, rfl⟩ := hp₂
    have hg := (adjacent_mem_inf hp g).mp ⟨hp₁, ⟨_, ⟨g, rfl⟩, rfl⟩⟩
    exact fun h => (adjacent_action_horizontal hp g hL).mp h hg

/-- At a prime level `p`, the canonical comparison from the amalgam of the integral copy
of `SL(2, ℤ)` and its `diag(1, p)`-conjugate over their common `Γ₀(p)` image to
`SL(2, ℤ[1/p])` is bijective. -/
theorem awayAmalgamatedProductComparison_bijective (p : ℕ) (hp : p.Prime) :
    Function.Bijective (Subgroup.amalgamatedProductComparison
      (awayIntegralSubgroup p) (awayAdjacentSubgroup p)) := by
  refine ⟨@away_pingPong p ⟨hp⟩, MonoidHom.range_eq_top.mp ?_⟩
  rw [Subgroup.amalgamatedProduct.comparison_range, away_sup_eq_top p hp]

end Matrix.SpecialLinearGroup

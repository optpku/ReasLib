/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.SetTheory.Cardinal.Basic
public import ReasLib.GroupTheory.SQUniversal
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.RingTheory.PrincipalIdealDomain
import ReasLib.GroupTheory.FreeGroup.ExponentSum
import ReasLib.GroupTheory.PresentedGroup.OneRelator

/-!
# SQ-universality of one-relator groups

A group with a one-relator presentation on at least three generators is
SQ-universal. The proof changes free generators to arrange zero exponent sum
in one generator. The resulting homomorphism to the integers has a kernel
that surjects onto any countable group, exhibiting that group as a quotient
of a subgroup.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory* (1977), Chapter 2.
-/

public section

universe u v w

open scoped BigOperators

private def window {R : Type*} [Zero R] {L : ℕ} (c : Bool × Fin L → R)
    (b : Bool) (j : ℤ) : R :=
  if hj : 0 ≤ j ∧ j < (L : ℤ) then c (b, ⟨j.toNat, by omega⟩) else 0

private def row {R : Type*} [Ring R] (trace : List (Bool × ℤ × ℤ))
    (read : Bool → ℤ → R) (j : ℤ) : R :=
  (trace.map fun (b, k, s) ↦ (s : R) * read b (j + k)).sum

private theorem row_map {R T : Type*} [Ring R] [Ring T] (f : R →+* T)
    (trace : List (Bool × ℤ × ℤ)) (read : Bool → ℤ → R) (j : ℤ) :
    f (row trace read j) = row trace (fun b k ↦ f (read b k)) j := by
  induction trace with
  | nil => simp [row]
  | cons x xs ih =>
      rcases x with ⟨b, k, s⟩
      simp only [row, List.map_cons, List.sum_cons, map_add, map_mul, map_intCast] at ih ⊢
      rw [ih]

private theorem row_smul {R : Type*} [CommRing R] (trace : List (Bool × ℤ × ℤ))
    (read : Bool → ℤ → R) (j : ℤ) (d : R) :
    row trace (fun b k ↦ d * read b k) j = d * row trace read j := by
  induction trace with
  | nil => simp [row]
  | cons x xs ih =>
      rcases x with ⟨b, k, s⟩
      simp only [row, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, mul_add]
      ac_rfl

private theorem row_congr {R : Type*} [Ring R] {trace : List (Bool × ℤ × ℤ)}
    {f g : Bool → ℤ → R} {j : ℤ} (h : ∀ (b k s), (b, k, s) ∈ trace → f b (j + k) = g b (j + k)) :
    row trace f j = row trace g j := by
  unfold row
  congr 1
  apply List.map_congr_left
  rintro ⟨b, k, s⟩ hx
  exact congrArg ((s : R) * ·) (h b k s hx)

private theorem row_zero {R : Type*} [Ring R] (trace : List (Bool × ℤ × ℤ)) (j : ℤ) :
    row trace (fun _ _ ↦ (0 : R)) j = 0 := by
  simp [row]

private def rowSystem (trace : List (Bool × ℤ × ℤ)) (L : ℕ) (m : ℤ) :
    (Bool × Fin L → ℚ) →ₗ[ℚ] ({j // j ∈ Finset.Ico (-m) ((L : ℤ) + m)} → ℚ) where
  toFun c j := row trace (window c) j
  map_add' c d := by
    funext j
    induction trace with
    | nil => simp [row]
    | cons x xs ih =>
        rcases x with ⟨b, k, s⟩
        simp only [row, List.map_cons, List.sum_cons, Pi.add_apply] at ih ⊢
        rw [ih]
        have he : ∀ i, window (c + d) b i = window c b i + window d b i := by
          intro i
          unfold window
          split <;> simp
        rw [he, mul_add]
        ac_rfl
  map_smul' d c := by
    funext j
    change row trace (window (d • c)) j = d * row trace (window c) j
    rw [← row_smul]
    apply row_congr
    intro b k s _
    unfold window
    split <;> simp [smul_eq_mul]

private theorem window_cast {L : ℕ} (c : Bool × Fin L → ℤ) (b : Bool) (j : ℤ) :
    ((window c b j : ℤ) : ℚ) = window (fun i ↦ (c i : ℚ)) b j := by
  unfold window
  split <;> simp

private theorem primitiveKernel {ι : Type*} [Fintype ι] (v : ι → ℤ) (hv : v ≠ 0) :
    ∃ (d : ℤ) (c z : ι → ℤ), d ≠ 0 ∧ (∀ i, v i = d * c i) ∧
      ∑ i, z i * c i = 1 := by
  classical
  -- The positive generator of the ideal of entries is their gcd.
  let I : Ideal ℤ := Ideal.span (Set.range v)
  let g := Submodule.IsPrincipal.generator I
  have hg : g ≠ 0 := by
    intro h
    apply hv
    funext i
    have hx : v i ∈ I := Ideal.subset_span (Set.mem_range_self i)
    have hd := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp hx
    change g ∣ v i at hd
    simpa [h] using hd
  obtain ⟨z, hz⟩ := (Ideal.mem_span_range_iff_exists_fun).mp
    (Submodule.IsPrincipal.generator_mem I)
  change (∑ i, z i * v i) = g at hz
  have hdiv (i : ι) : g ∣ v i :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp (Ideal.subset_span (Set.mem_range_self i))
  let d : ℤ := g.natAbs
  have hd : d ≠ 0 := by simp [d, hg]
  have hdiv' (i : ι) : d ∣ v i := (Int.natAbs_dvd).mpr (hdiv i)
  choose c hc using hdiv'
  have hg' : g = d ∨ g = -d := by
    change g = (g.natAbs : ℤ) ∨ g = -(g.natAbs : ℤ)
    omega
  let z' (i : ι) := if g = d then z i else -z i
  have hsum : (∑ i, z' i * v i) = d := by
    by_cases h : g = d
    · simp only [z', ite_eq_left h]
      exact hz.trans h
    · have hneg := hg'.resolve_left h
      simp only [z', ite_eq_right h, neg_mul, Finset.sum_neg_distrib]
      rw [hz, hneg, neg_neg]
  refine ⟨d, c, z', hd, hc, ?_⟩
  simp_rw [hc, ← mul_assoc, mul_comm _ d, mul_assoc, ← Finset.mul_sum] at hsum
  exact mul_left_cancel₀ hd (hsum.trans (mul_one d).symm)

private theorem windowPattern (trace : List (Bool × ℤ × ℤ)) (m : ℕ)
    (hm : ∀ b k s, (b, k, s) ∈ trace → -(m : ℤ) ≤ k ∧ k ≤ m) :
    let L := 2 * m + 1
    ∃ c z : Bool × Fin L → ℤ,
      (∀ j, row trace (window c) j = 0) ∧ ∑ i, z i * c i = 1 := by
  classical
  dsimp
  let L := 2 * m + 1
  let A := rowSystem trace L m
  -- There are 2L coefficients and only L + 2m starting heights that can see them.
  have hA : LinearMap.ker A ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin, Fintype.card_coe, Int.card_Ico]
    dsimp [L]
    omega
  obtain ⟨q, hq, hq₀⟩ := ((LinearMap.ker A).ne_bot_iff).mp hA
  -- A common denominator clears the rational vector without changing its equations.
  let Q : Matrix (Bool × Fin L) Unit ℚ := fun i _ ↦ q i
  let v (i : Bool × Fin L) := Q.num i ()
  have hv : v ≠ 0 := by
    intro hv
    apply hq₀
    funext i
    have h := Q.num_div_den i ()
    change (v i : ℚ) / Q.den = q i at h
    simp [hv] at h
    exact h.symm
  have hcast (i : Bool × Fin L) : (v i : ℚ) = (Q.den : ℚ) * q i := by
    have h := Q.num_div_den i ()
    change (v i : ℚ) / Q.den = q i at h
    rw [div_eq_iff (Nat.cast_ne_zero.mpr Q.den_ne_zero), mul_comm] at h
    exact h
  obtain ⟨d, c, z, hd, hc, hz⟩ := primitiveKernel v hv
  refine ⟨c, z, ?_, hz⟩
  intro j
  by_cases hj : j ∈ Finset.Ico (-(m : ℤ)) ((L : ℤ) + m)
  · have hqj : row trace (window q) j = 0 :=
      congrFun (LinearMap.mem_ker.mp hq) ⟨j, hj⟩
    have hvj : row trace (window v) j = 0 := by
      have h : ((row trace (window v) j : ℤ) : ℚ) = 0 := by
        change (Int.castRingHom ℚ) (row trace (window v) j) = 0
        rw [row_map]
        have hw : (fun b k ↦ (Int.castRingHom ℚ) (window v b k)) =
            fun b k ↦ (Q.den : ℚ) * window q b k := by
          funext b k
          change ((window v b k : ℤ) : ℚ) = _
          rw [window_cast]
          simp only [hcast]
          unfold window
          split <;> simp
        rw [hw, row_smul, hqj, mul_zero]
      exact_mod_cast h
    have hw : window v = fun b k ↦ d * window c b k := by
      funext b k
      unfold window
      split <;> simp [hc]
    rw [hw, row_smul] at hvj
    exact (mul_eq_zero.mp hvj).resolve_left hd
  · trans row trace (fun _ _ ↦ 0) j
    · apply row_congr
      intro b k s h
      obtain ⟨hk₀, hk₁⟩ := hm b k s h
      unfold window
      rw [dite_eq_right]
      simp only [Finset.mem_Ico, not_and] at hj
      omega
    · apply row_zero

private def shift {H : Type*} [Group H] : Multiplicative ℤ →* MulAut (ℤ → H) where
  toFun k :=
    { toFun := fun f j ↦ f (j + k.toAdd)
      invFun := fun f j ↦ f (j - k.toAdd)
      left_inv := fun f ↦ funext fun j ↦ congrArg f (by omega)
      right_inv := fun f ↦ funext fun j ↦ congrArg f (by omega)
      map_mul' := fun _ _ ↦ rfl }
  map_one' := by ext f j; change f (j + 0) = f j; simp
  map_mul' k l := by
    ext f j
    change f (j + (k.toAdd + l.toAdd)) = f (j + k.toAdd + l.toAdd)
    rw [add_assoc]

private def signed (positive : Bool) : ℤ := bif positive then 1 else -1

private noncomputable def stationaryTag {X : Type*} (a b x : X) : Option Bool := by
  classical
  exact if x = a then some false else if x = b then some true else none

private noncomputable def walk {X : Type*} (t a b : X) :
    List (X × Bool) → ℤ → List (Bool × ℤ × ℤ)
  | [], _ => []
  | (x, positive) :: xs, k => by
      classical
      exact if x = t then walk t a b xs (k + signed positive)
        else match stationaryTag a b x with
        | none => walk t a b xs k
        | some i => (i, k, signed positive) :: walk t a b xs k

private theorem walk_bound {X : Type*} (t a b : X) (word : List (X × Bool)) (k : ℤ) :
    ∀ i l s, (i, l, s) ∈ walk t a b word k →
      k - (word.length : ℤ) ≤ l ∧ l ≤ k + (word.length : ℤ) := by
  classical
  induction word generalizing k with
  | nil => simp [walk]
  | cons x xs ih =>
      rcases x with ⟨x, positive⟩
      intro i l s hs
      by_cases ht : x = t
      · simp only [walk, ite_eq_left ht] at hs
        obtain ⟨h₀, h₁⟩ := ih _ _ _ _ hs
        cases positive <;> simp [signed] at h₀ h₁ <;> simp <;> omega
      · simp only [walk, ite_eq_right ht] at hs
        cases hi : stationaryTag a b x with
        | none =>
            rw [hi] at hs
            obtain ⟨h₀, h₁⟩ := ih _ _ _ _ hs
            simp
            omega
        | some d =>
            simp only [hi, List.mem_cons, Prod.mk.injEq] at hs
            rcases hs with h | h
            · simp
              omega
            · obtain ⟨h₀, h₁⟩ := ih _ _ _ _ h
              simp
              omega

private noncomputable def shiftGenerator {X H : Type*} [Group H] (t a b : X)
    (f : Bool → ℤ → H) (x : X) : (ℤ → H) ⋊[shift] (Multiplicative ℤ) := by
  classical
  exact if x = t then SemidirectProduct.inr (Multiplicative.ofAdd 1)
    else match stationaryTag a b x with
    | none => 1
    | some i => SemidirectProduct.inl (f i)

private theorem right_lift_shiftGenerator {X H : Type*} [Group H] (t a b : X)
    (f : Bool → ℤ → H) :
    SemidirectProduct.rightHom.comp (FreeGroup.lift (shiftGenerator t a b f)) =
      FreeGroup.exponentSumHom t := by
  classical
  apply FreeGroup.ext_hom
  intro x
  simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
  by_cases ht : x = t
  · subst x
    simp [shiftGenerator]
  · cases hs : stationaryTag a b x <;> simp [shiftGenerator, ht, hs]

private theorem evaluateWalk {X H : Type*} [Group H] (t a b : X) (f : Bool → ℤ → H)
    (word : List (X × Bool)) (k j : ℤ) :
    (FreeGroup.lift (shiftGenerator t a b f) (FreeGroup.mk word)).left (j + k) =
      ((walk t a b word k).map fun (i, l, s) ↦ f i (j + l) ^ s).prod := by
  classical
  induction word generalizing k with
  | nil => rfl
  | cons x xs ih =>
      rcases x with ⟨x, positive⟩
      let g := FreeGroup.lift (shiftGenerator t a b f) (FreeGroup.mk xs)
      rw [FreeGroup.lift_mk, List.map_cons, List.prod_cons, ← FreeGroup.lift_mk]
      change ((bif positive then shiftGenerator t a b f x else
        (shiftGenerator t a b f x)⁻¹) * g).left (j + k) = _
      by_cases ht : x = t
      · simp only [shiftGenerator, ite_eq_left ht, walk]
        cases positive
        · simp only [Bool.cond_false, ← map_inv, SemidirectProduct.mul_left,
            SemidirectProduct.left_inr, SemidirectProduct.right_inr, one_mul, signed]
          change g.left (j + k + (-1)) = _
          rw [add_assoc]
          exact ih _
        · simp only [Bool.cond_true, SemidirectProduct.mul_left,
            SemidirectProduct.left_inr, SemidirectProduct.right_inr, one_mul, signed]
          change g.left (j + k + 1) = _
          rw [add_assoc]
          exact ih _
      · simp only [shiftGenerator, ite_eq_right ht, walk]
        cases hi : stationaryTag a b x with
        | none =>
            cases positive
            · simpa only [Bool.cond_false, inv_one, one_mul] using ih k
            · simpa only [Bool.cond_true, one_mul] using ih k
        | some i =>
            simp only [List.map_cons, List.prod_cons]
            cases positive
            · simp only [Bool.cond_false, ← map_inv, SemidirectProduct.mul_left,
                SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, MulAut.one_apply,
                Pi.mul_apply, Pi.inv_apply, signed, zpow_neg_one]
              change _ * (FreeGroup.lift (shiftGenerator t a b f) (FreeGroup.mk xs)).left (j + k) = _
              rw [ih]
            · simp only [Bool.cond_true, SemidirectProduct.mul_left,
                SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, MulAut.one_apply,
                Pi.mul_apply, signed, zpow_one]
              change _ * (FreeGroup.lift (shiftGenerator t a b f) (FreeGroup.mk xs)).left (j + k) = _
              rw [ih]

private def inWindow (L : ℕ) (D : ℤ) (j : ℤ) (n : ℕ) : Prop :=
  0 ≤ j - D * (n : ℤ) ∧ j - D * (n : ℤ) < (L : ℤ)

private theorem inWindow_separated {m L n n' : ℕ} {j k k' : ℤ}
    (hk : -(m : ℤ) ≤ k ∧ k ≤ m) (hk' : -(m : ℤ) ≤ k' ∧ k' ≤ m)
    (h : inWindow L ((L : ℤ) + 2 * m) (j + k) n)
    (h' : inWindow L ((L : ℤ) + 2 * m) (j + k') n') : n = n' := by
  let D : ℤ := (L : ℤ) + 2 * m
  have hD : 0 ≤ D := by dsimp [D]; omega
  have aux (n n' : ℕ) (k k' : ℤ) (hn : n < n')
      (hk : -(m : ℤ) ≤ k) (hk' : k' ≤ m)
      (h : inWindow L D (j + k) n) (h' : inWindow L D (j + k') n') : False := by
    have hn' : (n : ℤ) + 1 ≤ (n' : ℤ) := by omega
    have hh := mul_le_mul_of_nonneg_left hn' hD
    rw [mul_add, mul_one] at hh
    unfold inWindow at h h'
    have hD' : D = (L : ℤ) + 2 * m := rfl
    omega
  rcases lt_trichotomy n n' with hn | hn | hn
  · exact (aux n n' k k' hn hk.1 hk'.2 h h').elim
  · exact hn
  · exact (aux n' n k' k hn hk'.1 hk.2 h' h).elim

private def windowValue {H : Type*} [Group H] {L : ℕ} (D : ℤ)
    (h : ℕ → H) (c : Bool × Fin L → ℤ) (i : Bool) (j : ℤ) : H :=
  let n := (j / D).toNat
  h n ^ window c i (j - D * (n : ℤ))

private theorem windowValue_in {H : Type*} [Group H] {L : ℕ} {D j : ℤ} {n : ℕ}
    (hD : 0 < D) (hLD : (L : ℤ) ≤ D) (hj : inWindow L D j n)
    (h : ℕ → H) (c : Bool × Fin L → ℤ) (i : Bool) :
    windowValue D h c i j = h n ^ window c i (j - D * (n : ℤ)) := by
  unfold inWindow at hj
  have hlo : (n : ℤ) ≤ j / D := (Int.le_ediv_iff_mul_le hD).2 (by
    rw [mul_comm]
    omega)
  have hhi : j / D < (n : ℤ) + 1 := (Int.ediv_lt_iff_lt_mul hD).2 (by
    rw [add_mul, one_mul, mul_comm (n : ℤ) D]
    omega)
  have hn : (j / D).toNat = n := by omega
  simp [windowValue, hn]

private theorem windowValue_out {H : Type*} [Group H] {L : ℕ} {D j : ℤ}
    (hj : ∀ n : ℕ, ¬ inWindow L D j n)
    (h : ℕ → H) (c : Bool × Fin L → ℤ) (i : Bool) :
    windowValue D h c i j = 1 := by
  have hn := hj (j / D).toNat
  unfold inWindow at hn
  simp only [windowValue, window, dite_eq_right hn, zpow_zero]

private theorem windowValue_row {H : Type*} [Group H] {L : ℕ} (m : ℕ)
    (hL : 0 < L) (h : ℕ → H) (c : Bool × Fin L → ℤ)
    (trace : List (Bool × ℤ × ℤ))
    (hb : ∀ i k s, (i, k, s) ∈ trace → -(m : ℤ) ≤ k ∧ k ≤ m)
    (hc : ∀ j, row trace (window c) j = 0) (j : ℤ) :
    ((trace.map fun (i, k, s) ↦ windowValue ((L : ℤ) + 2 * m) h c i (j + k) ^ s).prod) = 1 := by
  classical
  let D : ℤ := (L : ℤ) + 2 * m
  have hD : 0 < D := by dsimp [D]; omega
  have hLD : (L : ℤ) ≤ D := by dsimp [D]; omega
  have sameWindow : ∃ n : ℕ, ∀ i k s, (i, k, s) ∈ trace →
      windowValue D h c i (j + k) = h n ^ window c i (j - D * (n : ℤ) + k) := by
    by_cases he : ∃ (i : Bool) (k s : ℤ) (n : ℕ),
        (i, k, s) ∈ trace ∧ inWindow L D (j + k) n
    · obtain ⟨i, k, s, n, hs, hn⟩ := he
      refine ⟨n, fun i' k' s' hs' ↦ ?_⟩
      have eq : j + k' - D * (n : ℤ) = j - D * (n : ℤ) + k' := by omega
      by_cases he' : ∃ n', inWindow L D (j + k') n'
      · obtain ⟨n', hn'⟩ := he'
        have hnn := inWindow_separated (hb i k s hs) (hb i' k' s' hs') hn hn'
        subst n'
        rw [windowValue_in hD hLD hn', eq]
      · have hnone (n' : ℕ) : ¬ inWindow L D (j + k') n' := fun hn' ↦ he' ⟨n', hn'⟩
        have ho := hnone n
        unfold inWindow at ho
        rw [windowValue_out hnone, ← eq, window, dite_eq_right ho, zpow_zero]
    · refine ⟨0, fun i k s hs ↦ ?_⟩
      have hnone (n : ℕ) : ¬ inWindow L D (j + k) n := fun hn ↦ he ⟨i, k, s, n, hs, hn⟩
      rw [windowValue_out hnone, window]
      simp only [Nat.cast_zero, mul_zero, sub_zero]
      have ho : ¬ (0 ≤ j + k ∧ j + k < (L : ℤ)) := by simpa [inWindow] using hnone 0
      rw [dite_eq_right ho, zpow_zero]
  obtain ⟨n, hn⟩ := sameWindow
  change (trace.map fun (i, k, s) ↦ windowValue D h c i (j + k) ^ s).prod = 1
  have hmap : (trace.map fun (i, k, s) ↦ windowValue D h c i (j + k) ^ s) =
      trace.map (fun (i, k, s) ↦ h n ^ (s * window c i (j - D * (n : ℤ) + k))) := by
    apply List.map_congr_left
    rintro ⟨i, k, s⟩ hi
    change windowValue D h c i (j + k) ^ s =
      h n ^ (s * window c i (j - D * (n : ℤ) + k))
    rw [hn i k s hi, mul_comm s, zpow_mul]
  rw [hmap]
  have hprod (l : List ℤ) : (l.map fun e ↦ h n ^ e).prod = h n ^ l.sum := by
    induction l with
    | nil => simp
    | cons e es ih => simp [ih, zpow_add]
  let coeff (x : Bool × ℤ × ℤ) := x.2.2 * window c x.1 (j - D * (n : ℤ) + x.2.1)
  change (trace.map ((fun e ↦ h n ^ e) ∘ coeff)).prod = 1
  rw [← List.map_map, hprod]
  have hzero : (trace.map coeff).sum = 0 := by
    simpa only [row, Int.cast_id] using hc (j - D * (n : ℤ))
  rw [hzero, zpow_zero]

private theorem powers_mem_of_sum {H : Type*} [Group H] (J : Subgroup H) (g : H)
    {ι : Type*} (s : Finset ι) (c z : ι → ℤ) (hc : ∀ i, g ^ c i ∈ J) :
    g ^ (∑ i ∈ s, z i * c i) ∈ J := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, zpow_add, mul_comm (z i), zpow_mul]
      exact J.mul_mem (J.zpow_mem (hc i) _) ih

private theorem heightKernel_surjects {X H : Type*} [Group H] [Countable H]
    {t a b : X} (hat : a ≠ t) (hbt : b ≠ t) (hba : b ≠ a)
    (r : FreeGroup X) (hr : FreeGroup.exponentSumHom t r = 1) :
    ∃ (S : Subgroup (PresentedGroup (Set.singleton r))) (f : S →* H),
      Function.Surjective f := by
  classical
  obtain ⟨h, hh⟩ := exists_surjective_nat H
  let word := r.toWord
  have hword : FreeGroup.mk word = r := FreeGroup.mk_toWord
  let m := word.length
  let trace := walk t a b word 0
  have hbound : ∀ i k s, (i, k, s) ∈ trace → -(m : ℤ) ≤ k ∧ k ≤ m := by
    intro i k s hs
    simpa [m] using walk_bound t a b word 0 i k s hs
  -- A symmetric bound on the prefix heights gives a window wider than their span.
  obtain ⟨c, z, hc, hz⟩ := windowPattern trace m hbound
  let L := 2 * m + 1
  let D : ℤ := (L : ℤ) + 2 * m
  let f := windowValue D h c
  let gen := shiftGenerator t a b f
  have hre : ∀ s ∈ Set.singleton r, FreeGroup.lift gen s = 1 := by
    intro s hs
    rw [show s = r from hs]
    apply SemidirectProduct.ext
    · funext j
      change (FreeGroup.lift gen r).left j = 1
      rw [← hword]
      simpa only [add_zero] using (evaluateWalk t a b f word 0 j).trans
        (windowValue_row m (show 0 < L by dsimp [L]; omega) h c trace hbound hc j)
    · change (SemidirectProduct.rightHom.comp (FreeGroup.lift gen)) r = 1
      rw [right_lift_shiftGenerator]
      exact hr
  let F := PresentedGroup.toGroup hre
  let S := (SemidirectProduct.rightHom.comp F).ker
  have hS (x : S) : (F x.1).right = 1 := x.2
  -- Products in the shift kernel multiply their base functions pointwise.
  let ev : S →* H :=
    { toFun := fun x ↦ (F x.1).left 0
      map_one' := by simp
      map_mul' := fun x y ↦ by
        change (F (x.1 * y.1)).left 0 = _
        rw [map_mul, SemidirectProduct.mul_left, hS x, map_one, MulAut.one_apply]
        rfl }
  refine ⟨S, ev, ?_⟩
  have hT : F (PresentedGroup.of t) = SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
    simp [F, gen, shiftGenerator]
  let pick (i : Bool) := bif i then b else a
  have hB (i : Bool) : F (PresentedGroup.of (pick i)) = SemidirectProduct.inl (f i) := by
    cases i <;> simp [F, gen, pick, shiftGenerator, stationaryTag, hat, hbt, hba]
  -- Conjugating a stationary generator shifts its base function before evaluation.
  have imagePower (n : ℕ) (i : Bool × Fin L) : h n ^ c i ∈ ev.range := by
    let j : ℤ := D * (n : ℤ) + i.2.val
    let T := PresentedGroup.of (rels := Set.singleton r) t
    let B := PresentedGroup.of (rels := Set.singleton r) (pick i.1)
    have hp : F (T ^ j * B * T ^ (-j)) =
        SemidirectProduct.inl (shift (Multiplicative.ofAdd j) (f i.1)) := by
      rw [map_mul, map_mul, map_zpow, map_zpow, hT, hB]
      have hpow (k : ℤ) : (Multiplicative.ofAdd (1 : ℤ)) ^ k = Multiplicative.ofAdd k := by
        change Multiplicative.ofAdd (k * 1) = _
        rw [mul_one]
      simp only [← map_zpow (SemidirectProduct.inr (φ := shift (H := H))), hpow]
      exact (SemidirectProduct.inl_aut _ _).symm
    have hk : T ^ j * B * T ^ (-j) ∈ S := by
      change (F (T ^ j * B * T ^ (-j))).right = 1
      rw [hp, SemidirectProduct.right_inl]
    refine MonoidHom.mem_range.mpr ⟨⟨_, hk⟩, ?_⟩
    change (F (T ^ j * B * T ^ (-j))).left 0 = _
    rw [hp, SemidirectProduct.left_inl]
    change f i.1 (0 + j) = _
    rw [zero_add]
    have hi := i.2.isLt
    have hj : inWindow L D j n := by
      dsimp [inWindow, j]
      omega
    change windowValue D h c i.1 j = _
    rw [windowValue_in (by dsimp [D, L]; omega) (by dsimp [D]; omega) hj]
    have ho : j - D * (n : ℤ) = i.2.val := by dsimp [j]; omega
    rw [ho]
    congr 1
    unfold window
    split
    · congr
    · omega
  intro y
  obtain ⟨n, rfl⟩ := hh y
  apply MonoidHom.mem_range.mp
  simpa only [hz, zpow_one] using powers_mem_of_sum ev.range (h n) Finset.univ c z (imagePower n)

/-- A one-relator presentation on at least three generators defines an SQ-universal group. -/
theorem isSQUniversal_of_three_generator_one_relator_group {X : Type v}
    (r : FreeGroup X) (hX : 3 ≤ Cardinal.mk X) :
    IsSQUniversal.{v, w} (PresentedGroup (Set.singleton r)) := by
  have hle : Cardinal.lift.{v} (Cardinal.mk (Fin 3)) ≤ Cardinal.lift.{0} (Cardinal.mk X) := by
    simpa using hX
  obtain ⟨e⟩ := (Cardinal.lift_mk_le.mp hle)
  let x := e 0
  let y := e 1
  let z := e 2
  have hxy : x ≠ y := fun h ↦ by have := e.injective h; omega
  have hxz : x ≠ z := fun h ↦ by have := e.injective h; omega
  have hyz : y ≠ z := fun h ↦ by have := e.injective h; omega
  obtain ⟨aut, hzero⟩ := FreeGroup.exists_automorphism_exponentSum_eq_zero_of_ne hxy r
  apply IsSQUniversal.of_mulEquiv (PresentedGroup.relatorEquiv r aut).symm
  intro H _ _
  have hex : ∃ (S : Subgroup (PresentedGroup (Set.singleton (aut r)))) (f : S →* H),
      Function.Surjective f := by
    rcases hzero with ht | ht
    · refine heightKernel_surjects hxy.symm hxz.symm hyz.symm _ (toAdd_eq_zero.mp ?_)
      simpa only [FreeGroup.exponentSum] using ht
    · refine heightKernel_surjects hxy hyz.symm hxz.symm _ (toAdd_eq_zero.mp ?_)
      simpa only [FreeGroup.exponentSum] using ht
  obtain ⟨S, f, hf⟩ := hex
  let eQ := (QuotientGroup.quotientKerEquivOfSurjective f hf).symm
  exact ⟨S, f.ker, inferInstance, eQ.toMonoidHom, eQ.injective⟩

/-- A group with a chosen one-relator presentation on at least three generators is
SQ-universal. -/
theorem isSQUniversal_of_three_generator_one_relator_presentation
    {X : Type v} (r : FreeGroup X) {G : Type u} [Group G]
    (P : PresentedGroup (Set.singleton r) ≃* G) (hX : 3 ≤ Cardinal.mk X) :
    IsSQUniversal.{u, w} G :=
  IsSQUniversal.of_mulEquiv P (isSQUniversal_of_three_generator_one_relator_group r hX)

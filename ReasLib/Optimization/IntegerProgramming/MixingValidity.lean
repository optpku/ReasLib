/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.MixingInequality
public import ReasLib.Optimization.IntegerProgramming.MixingVertices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Ceiling slices, ray translations, and validity of the mixing inequalities. -/

public section

open scoped BigOperators Matrix

namespace MixingInequality

variable {n : ℕ}

noncomputable section

/-- The canonical point on the
slice `x 0 = c` takes the least integral successor coordinates allowed by the covering
inequalities. -/
@[expose] def sliceWitness
    (b : Fin n → ℚ) (c : ℝ) : Fin (n + 1) → ℝ :=
  Fin.cases c (fun i : Fin n ↦ (⌈(b i : ℝ) - c⌉ : ℝ))

/-- Every slice witness with
`0 ≤ c < 1` is already a mixed-integer generator of `mixingHull b`. -/
lemma sliceWitness_mem_mixingSet
    (b : Fin n → ℚ) {c : ℝ}
    (hc_nonneg : 0 ≤ c) (hc_lt_one : c < 1) :
    sliceWitness b c ∈ mixingSet b := by
  rw [mem_mixingSet_iff]
  refine ⟨hc_nonneg, ?_, ?_⟩
  · rw [mem_integerVectors_iff_forall]
    intro i
    refine ⟨⌈(b i : ℝ) - c⌉, ?_⟩
    simp [sliceWitness]
  · intro i
    have hceil : (b i : ℝ) - c ≤ (⌈(b i : ℝ) - c⌉ : ℝ) := by
      exact_mod_cast Int.le_ceil ((b i : ℝ) - c)
    have hcover : (b i : ℝ) ≤ c + (⌈(b i : ℝ) - c⌉ : ℝ) := by
      linarith
    simpa [sliceWitness, add_comm] using hcover

/-- Every slice witness with
`0 ≤ c < 1` already lies in `mixingHull b` because it is itself a generator. -/
lemma sliceWitness_mem_mixingHull
    (b : Fin n → ℚ) {c : ℝ}
    (hc_nonneg : 0 ≤ c) (hc_lt_one : c < 1) :
    sliceWitness b c ∈ mixingHull b := by
  simpa [mixingHull] using
    (subset_convexHull ℝ (mixingSet b) (sliceWitness_mem_mixingSet b hc_nonneg hc_lt_one))

/-- A positive mixing fractional part forces `⌈bᵢ⌉ = ⌊bᵢ⌋ + 1`. -/
lemma ceil_eq_floor_add_one_of_mixingFractionalPart_pos
    (b : Fin n → ℚ) {i : Fin n}
    (hi_pos : 0 < mixingFractionalPart b i) :
    (⌈b i⌉ : ℝ) = (⌊b i⌋ : ℝ) + 1 := by
  -- A positive fractional part means `bᵢ` is not integral, so the ceiling is the next integer.
  have hnot_int : b i ∉ Set.range (fun z : ℤ ↦ (z : ℚ)) := by
    intro hmem
    rcases hmem with ⟨z, hz⟩
    have hz' : ((b i : ℚ) : ℝ) = (z : ℝ) := by
      simpa using congrArg (fun q : ℚ ↦ (q : ℝ)) hz.symm
    have hfract_zero : mixingFractionalPart b i = 0 := by
      rw [mixingFractionalPart_eq_fract, hz']
      simp
    exact (ne_of_gt hi_pos) hfract_zero
  exact_mod_cast (Int.ceil_eq_floor_add_one_iff_notMem (b i)).2 hnot_int

/-- On the unit slice, the
shifted successor coordinate of the slice witness is the floor branch `0` or the ceiling branch
`1` according to whether the breakpoint `mixingFractionalPart b i` has already been reached. -/
lemma sliceWitness_shiftProfile
    (b : Fin n → ℚ) {c : ℝ}
    (hc_nonneg : 0 ≤ c) (hc_lt_one : c < 1) (i : Fin n) :
    sliceWitness b c i.succ - (⌊b i⌋ : ℝ) =
      if mixingFractionalPart b i ≤ c then 0 else 1 := by
  have hcoord :
      sliceWitness b c i.succ =
        if mixingFractionalPart b i ≤ c then (⌊b i⌋ : ℝ) else (⌈b i⌉ : ℝ) := by
    simpa [sliceWitness] using ceil_sub_eq_floor_or_ceil_by_fract (b := b) hc_nonneg hc_lt_one i
  rw [hcoord]
  by_cases hfi : mixingFractionalPart b i ≤ c
  · simp only [ite_eq_left hfi, sub_self]
  · simp only [ite_eq_right hfi]
    rw [ceil_eq_floor_add_one_of_mixingFractionalPart_pos b
      (hc_nonneg.trans_lt (lt_of_not_ge hfi))]
    ring

/-- The slice profile collapses
to the floor branch once the breakpoint has been reached. -/
lemma sliceWitness_shiftProfile_of_le
    (b : Fin n → ℚ) {c : ℝ}
    (hc_nonneg : 0 ≤ c) (hc_lt_one : c < 1) {i : Fin n}
    (hfi : mixingFractionalPart b i ≤ c) :
    sliceWitness b c i.succ - (⌊b i⌋ : ℝ) = 0 := by
  rw [sliceWitness_shiftProfile b hc_nonneg hc_lt_one i, ite_eq_left hfi]

/-- The slice profile collapses
to the ceiling branch while the breakpoint still lies ahead. -/
lemma sliceWitness_shiftProfile_of_lt
    (b : Fin n → ℚ) {c : ℝ}
    (hc_nonneg : 0 ≤ c) (hc_lt_one : c < 1) {i : Fin n}
    (hfi : c < mixingFractionalPart b i) :
    sliceWitness b c i.succ - (⌊b i⌋ : ℝ) = 1 := by
  rw [sliceWitness_shiftProfile b hc_nonneg hc_lt_one i, ite_eq_right (not_le.mpr hfi)]

/-- Adding the head ray
preserves the mixed-integer generators. -/
lemma mixingSet_add_headRay_mem
    (b : Fin n → ℚ) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ mixingSet b) :
    x + exercise_3_29_ray (0 : Fin (n + 1)) ∈ mixingSet b := by
  rw [mem_mixingSet_iff] at hx ⊢
  rcases hx with ⟨hx0_nonneg, htail, hcover⟩
  refine ⟨?_, ?_, ?_⟩
  · have hhead : (x + exercise_3_29_ray (0 : Fin (n + 1))) 0 = x 0 + 1 := by
      simp [exercise_3_29_ray_apply]
    rw [hhead]
    linarith
  · rw [mem_integerVectors_iff_forall] at htail ⊢
    intro t
    rcases htail t with ⟨m, hm⟩
    refine ⟨m - 1, ?_⟩
    simp [exercise_3_29_ray_apply, hm, sub_eq_add_neg]
  · intro t
    have ht := hcover t
    have hmixed :
        (x + exercise_3_29_ray (0 : Fin (n + 1))) 0 +
            (x + exercise_3_29_ray (0 : Fin (n + 1))) t.succ =
          x 0 + x t.succ := by
      simp [exercise_3_29_ray_apply, sub_eq_add_neg]
      ring
    rw [hmixed]
    exact ht

/-- The head ray acts by a
recession direction on `mixingHull b`. -/
lemma mixingHull_add_headRay_mem
    (b : Fin n → ℚ) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ mixingHull b) :
    x + exercise_3_29_ray (0 : Fin (n + 1)) ∈ mixingHull b := by
  let r : Fin (n + 1) → ℝ := exercise_3_29_ray (0 : Fin (n + 1))
  let translated : Set (Fin (n + 1) → ℝ) := {y | y + r ∈ mixingHull b}
  have hsubset : mixingSet b ⊆ translated := by
    intro y hy
    change y + r ∈ mixingHull b
    simpa [mixingHull] using
      (subset_convexHull ℝ (mixingSet b) (mixingSet_add_headRay_mem b hy))
  have hconv : Convex ℝ translated := by
    intro y hy z hz a c ha hc hac
    change a • y + c • z + r ∈ mixingHull b
    have hcomb :
        a • (y + r) + c • (z + r) ∈ mixingHull b :=
      (convex_convexHull ℝ (mixingSet b)) hy hz ha hc hac
    have hrewrite :
        a • (y + r) + c • (z + r) = a • y + c • z + r := by
      ext j
      calc
        a * (y j + r j) + c * (z j + r j)
            = a * y j + c * z j + (a + c) * r j := by
                ring
        _ = a * y j + c * z j + r j := by
              rw [hac, one_mul]
        _ = (a • y + c • z + r) j := by
              simp [Pi.add_apply, Pi.smul_apply]
    rw [← hrewrite]
    exact hcomb
  have hxHull : x ∈ convexHull ℝ (mixingSet b) := by
    simpa [mixingHull] using hx
  exact convexHull_min hsubset hconv hxHull

/-- Every successor mixing relaxation ray also acts by a recession direction on `mixingHull b`. -/
lemma mixingHull_add_successorRay_mem
    (b : Fin n → ℚ) {x : Fin (n + 1) → ℝ} (i : Fin n)
    (hx : x ∈ mixingHull b) :
    x + exercise_3_29_ray i.succ ∈ mixingHull b := by
  let r : Fin (n + 1) → ℝ := exercise_3_29_ray i.succ
  let translated : Set (Fin (n + 1) → ℝ) := {y | y + r ∈ mixingHull b}
  have hsubset : mixingSet b ⊆ translated := by
    intro y hy
    change y + r ∈ mixingHull b
    simpa [mixingHull] using
      (subset_convexHull ℝ (mixingSet b) (mixingSet_add_successor_ray_mem hy i))
  have hconv : Convex ℝ translated := by
    intro y hy z hz a c ha hc hac
    change a • y + c • z + r ∈ mixingHull b
    have hcomb :
        a • (y + r) + c • (z + r) ∈ mixingHull b :=
      (convex_convexHull ℝ (mixingSet b)) hy hz ha hc hac
    have hrewrite :
        a • (y + r) + c • (z + r) = a • y + c • z + r := by
      ext j
      calc
        a * (y j + r j) + c * (z j + r j)
            = a * y j + c * z j + (a + c) * r j := by
                ring
        _ = a * y j + c * z j + r j := by
              rw [hac, one_mul]
        _ = (a • y + c • z + r) j := by
              simp [Pi.add_apply, Pi.smul_apply]
    rw [← hrewrite]
    exact hcomb
  have hxHull : x ∈ convexHull ℝ (mixingSet b) := by
    simpa [mixingHull] using hx
  exact convexHull_min hsubset hconv hxHull

/-- Along a strictly increasing fractional-part chain, every tail
member has fractional part at least that of the head. -/
private lemma fract_le_of_mem_chain
    (b : Fin n → ℚ) {i : Fin n} {is : List (Fin n)}
    (hchain : (i :: is).IsChain (fun j k ↦ mixingFractionalPart b j < mixingFractionalPart b k))
    {j : Fin n} (hj : j ∈ is) :
    mixingFractionalPart b i ≤ mixingFractionalPart b j := by
  exact le_of_lt (hchain.rel_cons hj)

/-- If every selected fractional part lies strictly above `c`, then the
slice witness at `c` makes the shifted type-one sum telescope to the last fractional part minus the
incoming base level. -/
lemma typeOneSumAux_slice_eq_last_sub_prev
    (b : Fin n → ℚ) {c : ℝ}
    (hc_nonneg : 0 ≤ c) (hc_lt_one : c < 1) :
    ∀ {prev : ℝ} {s : List (Fin n)},
      (∀ j ∈ s, c < mixingFractionalPart b j) →
      s.IsChain (fun j k ↦ mixingFractionalPart b j < mixingFractionalPart b k) →
      mixingInequalityTypeOneSumAux b (sliceWitness b c) prev s =
        match s.reverse with
        | [] => 0
        | last :: _ => mixingFractionalPart b last - prev
  | prev, [], hgt, hchain => by
      -- The empty selected list has no shifted contribution.
      simp [mixingInequalityTypeOneSumAux]
  | prev, [i], hgt, hchain => by
      -- The unique selected coordinate stays on the `1` branch because its fractional part
      -- lies strictly above the slice level.
      have hi_gt : c < mixingFractionalPart b i := hgt i (by simp)
      rw [mixingInequalityTypeOneSumAux,
        sliceWitness_shiftProfile_of_lt b hc_nonneg hc_lt_one hi_gt]
      simp [mixingInequalityTypeOneSumAux]
  | prev, i :: j :: is, hgt, hchain => by
      -- Every selected coordinate still lies above the slice level, so each contribution is `1`
      -- and the coefficients telescope along the tail.
      have hi_gt : c < mixingFractionalPart b i := hgt i (by simp)
      have htail_gt :
          ∀ k ∈ j :: is, c < mixingFractionalPart b k := by
        intro k hk
        exact hgt k (by simp [hk])
      rw [mixingInequalityTypeOneSumAux,
        sliceWitness_shiftProfile_of_lt b hc_nonneg hc_lt_one hi_gt]
      simp only [mul_one]
      rw [typeOneSumAux_slice_eq_last_sub_prev b hc_nonneg hc_lt_one
        (prev := mixingFractionalPart b i) (s := j :: is) htail_gt hchain.tail]
      cases hrev : (j :: is).reverse with
      | nil =>
          simp at hrev
      | cons last revTail =>
          simp [List.reverse_cons, hrev]

/-- At the slice level determined by a selected fractional part, the
shifted type-one sum telescopes to the last fractional part minus that selected level. -/
lemma typeOneSumAux_slice_eq_last_sub_target
    (b : Fin n → ℚ) {i : Fin n} {s : List (Fin n)}
    (hchain : s.IsChain (fun j k ↦ mixingFractionalPart b j < mixingFractionalPart b k))
    (hi : i ∈ s) :
    ∀ {prev : ℝ}, prev ≤ mixingFractionalPart b i →
      mixingInequalityTypeOneSumAux b
          (sliceWitness b (mixingFractionalPart b i)) prev s =
        match s.reverse with
        | [] => 0
        | last :: _ => mixingFractionalPart b last - mixingFractionalPart b i
  | prev, hprev_le => by
      -- Terms at or below the selected breakpoint contribute `0`, and the strict tail above that
      -- breakpoint contributes the remaining telescoping gap.
      have hfrac_nonneg : 0 ≤ mixingFractionalPart b i :=
        (by simpa [mixingFractionalPart_eq_fract] using Int.fract_nonneg ((b i : ℚ) : ℝ))
      have hfrac_lt_one : mixingFractionalPart b i < 1 := by
        rw [mixingFractionalPart_eq_fract]
        exact Int.fract_lt_one (((b i : ℚ) : ℝ))
      cases s with
      | nil =>
          cases hi
      | cons j js =>
          rcases List.mem_cons.mp hi with rfl | htail_mem
          · rw [mixingInequalityTypeOneSumAux,
              sliceWitness_shiftProfile_of_le b hfrac_nonneg hfrac_lt_one le_rfl]
            simp only [mul_zero, zero_add]
            have htail_gt :
                ∀ k ∈ js, mixingFractionalPart b i < mixingFractionalPart b k := by
              intro k hk
              exact hchain.rel_cons hk
            rw [typeOneSumAux_slice_eq_last_sub_prev b hfrac_nonneg
              hfrac_lt_one (prev := mixingFractionalPart b i) (s := js) htail_gt hchain.tail]
            cases hrev : js.reverse with
            | nil =>
                simp [List.reverse_cons, hrev]
            | cons last revTail =>
                simp [List.reverse_cons, hrev]
          · have hj_le : mixingFractionalPart b j ≤ mixingFractionalPart b i :=
              fract_le_of_mem_chain b hchain htail_mem
            rw [mixingInequalityTypeOneSumAux,
              sliceWitness_shiftProfile_of_le b hfrac_nonneg hfrac_lt_one hj_le]
            simp only [mul_zero, zero_add]
            have htail :
                mixingInequalityTypeOneSumAux b
                    (sliceWitness b (mixingFractionalPart b i))
                    (mixingFractionalPart b j) js =
                  match js.reverse with
                  | [] => 0
                  | last :: _ => mixingFractionalPart b last - mixingFractionalPart b i := by
              exact typeOneSumAux_slice_eq_last_sub_target b hchain.tail
                htail_mem (prev := mixingFractionalPart b j) hj_le
            cases hrev : js.reverse with
            | nil =>
                have hjs : js = [] := by
                  simpa using hrev
                subst hjs
                simp at htail_mem
            | cons last revTail =>
                simpa [List.reverse_cons, hrev] using htail

/-- Translating by the head ray changes the shifted type-one sum by the
incoming base level minus the last selected fractional part. -/
private lemma typeOneSumAux_add_headRay
    (b : Fin n → ℚ) (x : Fin (n + 1) → ℝ) :
    ∀ prev : ℝ, ∀ s : List (Fin n),
      mixingInequalityTypeOneSumAux b (x + exercise_3_29_ray (0 : Fin (n + 1))) prev s =
        mixingInequalityTypeOneSumAux b x prev s +
          match s.reverse with
          | [] => 0
          | last :: _ => prev - mixingFractionalPart b last
  | prev, [] => by
      -- The empty selected set contributes no shifted sum.
      simp [mixingInequalityTypeOneSumAux]
  | prev, i :: is => by
      -- Each selected successor coordinate drops by `1`, and the coefficients telescope.
      have hcoord :
          (x + exercise_3_29_ray (0 : Fin (n + 1))) i.succ - (⌊b i⌋ : ℝ) =
            (x i.succ - (⌊b i⌋ : ℝ)) - 1 := by
        have hsucc_ne_zero : ¬ (i.succ : Fin (n + 1)) = 0 := by
          simp
        calc
          (x + exercise_3_29_ray (0 : Fin (n + 1))) i.succ - (⌊b i⌋ : ℝ)
              = (x i.succ + (-1 : ℝ)) - (⌊b i⌋ : ℝ) := by
                  simp [Pi.add_apply, exercise_3_29_ray_apply, hsucc_ne_zero]
          _ = (x i.succ - (⌊b i⌋ : ℝ)) - 1 := by
                ring
      rw [mixingInequalityTypeOneSumAux, hcoord, typeOneSumAux_add_headRay]
      cases hrev : is.reverse with
      | nil =>
          simp [mixingInequalityTypeOneSumAux, List.reverse_cons, hrev]
          ring
      | cons last revTail =>
          rw [mixingInequalityTypeOneSumAux]
          simp [List.reverse_cons, hrev]
          ring

/-- Translating by the head ray subtracts the last selected fractional
part from the shifted type-one sum. -/
lemma typeOneSum_add_headRay
    (b : Fin n → ℚ) (s : List (Fin n)) (x : Fin (n + 1) → ℝ) :
    mixingInequalityTypeOneSum b s (x + exercise_3_29_ray (0 : Fin (n + 1))) =
      mixingInequalityTypeOneSum b s x +
        match s.reverse with
        | [] => 0
        | last :: _ => -mixingFractionalPart b last := by
  -- Specialize the recursive head-ray transport at base level `0`.
  simpa [mixingInequalityTypeOneSum] using
    typeOneSumAux_add_headRay b x 0 s

/-- Starting from any base
level `prev ≤ c`, the slice witness at `c` satisfies every shifted type-one inequality attached
to a strictly increasing fractional-part chain above `prev`. -/
private lemma typeOneSumAux_last_le_sliceWitness
    (b : Fin n → ℚ) {c : ℝ}
    (hc_nonneg : 0 ≤ c) (hc_lt_one : c < 1) :
    ∀ {prev : ℝ} {s : List (Fin n)},
      prev ≤ c →
      (∀ j ∈ s, prev ≤ mixingFractionalPart b j) →
      s.IsChain (fun j k ↦ mixingFractionalPart b j < mixingFractionalPart b k) →
      match s.reverse with
      | [] => True
      | last :: _ =>
          mixingFractionalPart b last ≤
            c + mixingInequalityTypeOneSumAux b (sliceWitness b c) prev s
  | prev, s, hprev_le, hprev, hchain => by
      induction s generalizing prev with
      | nil =>
          -- The empty selected list has no terminal breakpoint inequality to check.
          simp
      | cons i is ih =>
          by_cases hi_le_c : mixingFractionalPart b i ≤ c
          · have hshift :
              sliceWitness b c i.succ - (⌊b i⌋ : ℝ) = 0 := by
              -- Once the current breakpoint is below the slice level, the witness uses the floor
              -- branch and contributes no new shifted slack.
              exact sliceWitness_shiftProfile_of_le
                (b := b) (c := c) hc_nonneg hc_lt_one (i := i) hi_le_c
            cases is with
            | nil =>
                -- For a singleton list, the target reduces to the breakpoint bound `fi ≤ c`.
                simpa [mixingInequalityTypeOneSumAux, hshift] using hi_le_c
            | cons j js =>
                have htail_chain :
                    (j :: js).IsChain
                      (fun j k ↦ mixingFractionalPart b j < mixingFractionalPart b k) := by
                  -- The recursive tail retains the same strict fractional-part chain.
                  simpa using hchain.tail
                have htail_prev :
                    ∀ k ∈ j :: js, mixingFractionalPart b i ≤ mixingFractionalPart b k := by
                  intro k hk
                  exact fract_le_of_mem_chain b hchain hk
                have htail :=
                  ih (prev := mixingFractionalPart b i) hi_le_c htail_prev htail_chain
                cases hrev : (j :: js).reverse with
                | nil =>
                    simp at hrev
                | cons last revTail =>
                    -- After the head contributes `0`, the target is exactly the recursive tail
                    -- inequality written in the same reverse normal form.
                    rw [hrev] at htail
                    simpa [mixingInequalityTypeOneSumAux, hshift, List.reverse_cons, hrev] using
                      htail
          · have hi_gt : c < mixingFractionalPart b i := lt_of_not_ge hi_le_c
            have hall_gt : ∀ k ∈ i :: is, c < mixingFractionalPart b k := by
              intro k hk
              by_cases hk_head : k = i
              · simpa [hk_head] using hi_gt
              · have hk_tail : k ∈ is := by
                  simpa [hk_head] using hk
                have hi_le_k :
                    mixingFractionalPart b i ≤ mixingFractionalPart b k := by
                  exact fract_le_of_mem_chain b hchain hk_tail
                linarith
            have htel :=
              typeOneSumAux_slice_eq_last_sub_prev
                (b := b) hc_nonneg hc_lt_one (prev := prev) (s := i :: is) hall_gt hchain
            cases hrev : (i :: is).reverse with
            | nil =>
                simp at hrev
            | cons last revTail =>
                -- Above the slice level, the explicit telescope from the previous lemma reduces
                -- the target to the standing hypothesis `prev ≤ c`.
                rw [hrev] at htel
                have hlast :
                    mixingFractionalPart b last ≤
                      c + mixingInequalityTypeOneSumAux b (sliceWitness b c) prev
                        (i :: is) := by
                  linarith
                simpa using hlast

/-- Every slice witness on
`0 ≤ c < 1` already satisfies the full mixing-inequalities region. -/
lemma sliceWitness_mem_region
    (b : Fin n → ℚ) {c : ℝ}
    (hc_nonneg : 0 ≤ c) (hc_lt_one : c < 1) :
    sliceWitness b c ∈ region b := by
  have hmixSet : sliceWitness b c ∈ mixingSet b :=
    sliceWitness_mem_mixingSet b hc_nonneg hc_lt_one
  rw [mem_mixingSet_iff] at hmixSet
  rcases hmixSet with ⟨_, _, hcover⟩
  refine ⟨hc_nonneg, ?_⟩
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro i hi_zero
      -- The zero-fraction singleton covers are already part of the generator witness.
      simpa [sliceWitness] using hcover i
    · intro i s hs
      cases s with
      | nil =>
          cases hs
      | cons j js =>
          simp [IsZeroStartMixingIndexSequence] at hs
          rcases hs with ⟨hi_zero, _hi_lt, hsMix⟩
          rcases hsMix with ⟨_hfirst_pos, _hindexChain, hfracChain⟩
          have htail :
              match (j :: js).reverse with
              | [] => True
              | last :: _ =>
                  mixingFractionalPart b last ≤
                    c + mixingInequalityTypeOneSumAux b (sliceWitness b c) 0 (j :: js) := by
            -- The zero-start family reduces to the positive tail with base level `prev = 0`.
            simpa using
              typeOneSumAux_last_le_sliceWitness
                (b := b) hc_nonneg hc_lt_one (prev := 0) (s := j :: js) hc_nonneg
                (fun k _hk ↦ (by simpa [mixingFractionalPart_eq_fract] using Int.fract_nonneg ((b k : ℚ) : ℝ))) hfracChain
          cases hrev : (j :: js).reverse with
          | nil =>
              simp at hrev
          | cons last revTail =>
              have hshift_zero :
                  sliceWitness b c i.succ - (⌊b i⌋ : ℝ) = 0 := by
                -- Zero fractional part is already below any slice level `c ≥ 0`.
                apply sliceWitness_shiftProfile_of_le b hc_nonneg hc_lt_one
                simpa [hi_zero] using hc_nonneg
              rw [hrev] at htail
              have hsrc :
                  mixingFractionalPart b last ≤
                    c + mixingInequalityTypeOneSumAux b (sliceWitness b c) 0 (j :: js) +
                      (1 - mixingFractionalPart b last) *
                        (sliceWitness b c i.succ - (⌊b i⌋ : ℝ)) := by
                rw [hshift_zero]
                simpa using htail
              simpa [typeTwoZeroStart, mixingInequalityTypeOneSum, sliceWitness,
                hrev] using hsrc
  · intro s hs
    cases s with
    | nil =>
        cases hs
    | cons first tail =>
        simp [IsMixingIndexSequence] at hs
        rcases hs with ⟨hfirst_pos, _hindexChain, hfracChain⟩
        constructor
        · -- The public type-one inequality is exactly the repaired source-facing tail inequality.
          have htypeOne :=
            typeOneSumAux_last_le_sliceWitness
              (b := b) hc_nonneg hc_lt_one (prev := 0) (s := first :: tail) hc_nonneg
              (fun j _hj ↦ (by simpa [mixingFractionalPart_eq_fract] using Int.fract_nonneg ((b j : ℚ) : ℝ))) hfracChain
          cases hrev : (first :: tail).reverse with
          | nil =>
              simp at hrev
          | cons last revTail =>
              rw [hrev] at htypeOne
              simpa [typeOne, hrev, mixingInequalityTypeOneSum, sliceWitness] using htypeOne
        ·
          have htypeOne :
              match (first :: tail).reverse with
              | [] => True
              | last :: _ =>
                  mixingFractionalPart b last ≤
                    c + mixingInequalityTypeOneSumAux b (sliceWitness b c) 0
                      (first :: tail) := by
            -- Reuse the same tail inequality before adding the nonnegative type-two correction.
            simpa using
              typeOneSumAux_last_le_sliceWitness
                (b := b) hc_nonneg hc_lt_one (prev := 0) (s := first :: tail) hc_nonneg
                (fun j _hj ↦ (by simpa [mixingFractionalPart_eq_fract] using Int.fract_nonneg ((b j : ℚ) : ℝ))) hfracChain
          have hfirst_shift_nonneg :
              0 ≤ sliceWitness b c first.succ - (⌊b first⌋ : ℝ) := by
            -- The slice witness shift is always either `0` or `1`.
            rw [sliceWitness_shiftProfile b hc_nonneg hc_lt_one first]
            split_ifs <;> norm_num
          cases hrev : (first :: tail).reverse with
          | nil =>
              simp at hrev
          | cons last revTail =>
              have hlast_lt_one : mixingFractionalPart b last < 1 := by
                simpa [mixingFractionalPart_eq_fract] using
                  Int.fract_lt_one (((b last : ℚ) : ℝ))
              have hcoeff_nonneg : 0 ≤ 1 - mixingFractionalPart b last := by
                linarith
              rw [hrev] at htypeOne
              have hcorrection_nonneg :
                  0 ≤
                    (1 - mixingFractionalPart b last) *
                      (sliceWitness b c first.succ - (⌊b first⌋ : ℝ)) := by
                exact mul_nonneg hcoeff_nonneg hfirst_shift_nonneg
              have hsrc :
                  mixingFractionalPart b last ≤
                    c + mixingInequalityTypeOneSumAux b (sliceWitness b c) 0
                        (first :: tail) +
                      (1 - mixingFractionalPart b last) *
                        (sliceWitness b c first.succ - (⌊b first⌋ : ℝ)) := by
                linarith
              simpa [typeTwo, mixingInequalityTypeOneSum, sliceWitness, hrev]
                using hsrc

/-- Adding the head ray
preserves the mixing-inequalities region. -/
lemma region_add_headRay_mem
    (b : Fin n → ℚ) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ region b) :
    x + exercise_3_29_ray (0 : Fin (n + 1)) ∈ region b := by
  rcases hx with ⟨hx0_nonneg, ⟨⟨hxZeroCover, hxZeroStart⟩, hxPositive⟩⟩
  refine ⟨?_, ?_⟩
  · -- The head ray raises the zeroth coordinate by one.
    have hhead : (x + exercise_3_29_ray (0 : Fin (n + 1))) 0 = x 0 + 1 := by
      simp [exercise_3_29_ray_apply]
    rw [hhead]
    linarith
  · refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro i hi_zero
        -- The head ray preserves the zero-cover sums exactly.
        have hcover := hxZeroCover i hi_zero
        simpa [exercise_3_29_ray_apply, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
          using hcover
      · intro i s hs
        have hxIneq := hxZeroStart i s hs
        cases hrev : s.reverse with
        | nil =>
            simpa [typeTwoZeroStart, hrev]
        | cons last revTail =>
            rw [typeTwoZeroStart, hrev] at hxIneq ⊢
            have hsum :
                mixingInequalityTypeOneSum b s
                    (x + exercise_3_29_ray (0 : Fin (n + 1))) =
                  mixingInequalityTypeOneSum b s x - mixingFractionalPart b last := by
              simpa [hrev, sub_eq_add_neg] using typeOneSum_add_headRay b s x
            have hhead : (x + exercise_3_29_ray (0 : Fin (n + 1))) 0 = x 0 + 1 := by
              simp [exercise_3_29_ray_apply]
            have hshift :
                (x + exercise_3_29_ray (0 : Fin (n + 1))) i.succ - (⌊b i⌋ : ℝ) =
                  (x i.succ - (⌊b i⌋ : ℝ)) - 1 := by
              have hsucc_ne_zero : ¬ (i.succ : Fin (n + 1)) = 0 := by
                simp
              calc
                (x + exercise_3_29_ray (0 : Fin (n + 1))) i.succ - (⌊b i⌋ : ℝ)
                    = (x i.succ + (-1 : ℝ)) - (⌊b i⌋ : ℝ) := by
                        simp [Pi.add_apply, exercise_3_29_ray_apply, hsucc_ne_zero]
                _ = (x i.succ - (⌊b i⌋ : ℝ)) - 1 := by ring
            rw [hsum, hhead, hshift]
            linarith
    · intro s hs
      rcases hxPositive s hs with ⟨hxTypeOne, hxTypeTwo⟩
      constructor
      · cases s with
        | nil =>
            cases hs
        | cons first tail =>
            cases hrev : (first :: tail).reverse with
            | nil =>
                simp at hrev
            | cons last revTail =>
                rw [typeOne, hrev] at hxTypeOne ⊢
                have hsum :
                    mixingInequalityTypeOneSum b (first :: tail)
                        (x + exercise_3_29_ray (0 : Fin (n + 1))) =
                      mixingInequalityTypeOneSum b (first :: tail) x -
                        mixingFractionalPart b last := by
                  simpa [hrev, sub_eq_add_neg] using
                    typeOneSum_add_headRay b (first :: tail) x
                have hhead :
                    (x + exercise_3_29_ray (0 : Fin (n + 1))) 0 = x 0 + 1 := by
                  simp [exercise_3_29_ray_apply]
                have hlast_lt_one : mixingFractionalPart b last < 1 := by
                  simpa [mixingFractionalPart_eq_fract] using
                    Int.fract_lt_one (((b last : ℚ) : ℝ))
                rw [hsum, hhead]
                linarith
      · cases s with
        | nil =>
            cases hs
        | cons first tail =>
            cases hrev : (first :: tail).reverse with
            | nil =>
                simp at hrev
            | cons last revTail =>
                have hxTypeTwo' :
                    mixingFractionalPart b last ≤
                      x 0 + mixingInequalityTypeOneSum b (first :: tail) x +
                        (1 - mixingFractionalPart b last) * (x first.succ - (⌊b first⌋ : ℝ)) := by
                  simpa [typeTwo, hrev] using hxTypeTwo
                have hsum :
                    mixingInequalityTypeOneSum b (first :: tail)
                        (x + exercise_3_29_ray (0 : Fin (n + 1))) =
                      mixingInequalityTypeOneSum b (first :: tail) x -
                        mixingFractionalPart b last := by
                  simpa [hrev, sub_eq_add_neg] using
                    typeOneSum_add_headRay b (first :: tail) x
                have hhead :
                    (x + exercise_3_29_ray (0 : Fin (n + 1))) 0 = x 0 + 1 := by
                  simp [exercise_3_29_ray_apply]
                have hshift :
                    (x + exercise_3_29_ray (0 : Fin (n + 1))) first.succ - (⌊b first⌋ : ℝ) =
                      (x first.succ - (⌊b first⌋ : ℝ)) - 1 := by
                  have hsucc_ne_zero : ¬ (first.succ : Fin (n + 1)) = 0 := by
                    simp
                  calc
                    (x + exercise_3_29_ray (0 : Fin (n + 1))) first.succ - (⌊b first⌋ : ℝ)
                        = (x first.succ + (-1 : ℝ)) - (⌊b first⌋ : ℝ) := by
                            simp [Pi.add_apply, exercise_3_29_ray_apply, hsucc_ne_zero]
                    _ = (x first.succ - (⌊b first⌋ : ℝ)) - 1 := by ring
                have hgoal :
                    mixingFractionalPart b last ≤
                      (x + exercise_3_29_ray (0 : Fin (n + 1))) 0 +
                        mixingInequalityTypeOneSum b (first :: tail)
                          (x + exercise_3_29_ray (0 : Fin (n + 1))) +
                        (1 - mixingFractionalPart b last) *
                          ((x + exercise_3_29_ray (0 : Fin (n + 1))) first.succ -
                            (⌊b first⌋ : ℝ)) := by
                  rw [hsum, hhead, hshift]
                  linarith
                simpa [typeTwo, hrev] using hgoal

/-- Adding a successor ray can
only increase the shifted type-one sum along a strictly increasing fractional-part chain. -/
private lemma typeOneSumAux_le_add_successorRay
    (b : Fin n → ℚ) (x : Fin (n + 1) → ℝ) (i : Fin n) :
    ∀ {prev : ℝ} {s : List (Fin n)},
      (∀ j ∈ s, prev ≤ mixingFractionalPart b j) →
      s.IsChain (fun j k ↦ mixingFractionalPart b j < mixingFractionalPart b k) →
      mixingInequalityTypeOneSumAux b x prev s ≤
        mixingInequalityTypeOneSumAux b (x + exercise_3_29_ray i.succ) prev s := by
  intro prev s hprev hchain
  induction s generalizing prev with
  | nil =>
      -- The empty selected list contributes no shifted sum in either spelling.
      simp [mixingInequalityTypeOneSumAux]
  | cons j js ih =>
      -- Split on whether the successor ray hits the current selected coordinate.
      have hj_prev : prev ≤ mixingFractionalPart b j := hprev j (by simp)
      have htail_prev :
          ∀ k ∈ js, mixingFractionalPart b j ≤ mixingFractionalPart b k := by
        intro k hk
        exact fract_le_of_mem_chain b hchain hk
      have htail_chain :
          js.IsChain (fun j k ↦ mixingFractionalPart b j < mixingFractionalPart b k) := by
        simpa using hchain.tail
      have htail :=
        ih (prev := mixingFractionalPart b j) htail_prev htail_chain
      by_cases hji : j = i
      · subst j
        have hcoord :
            (x + exercise_3_29_ray i.succ) i.succ - (⌊b i⌋ : ℝ) =
              (x i.succ - (⌊b i⌋ : ℝ)) + 1 := by
          calc
            (x + exercise_3_29_ray i.succ) i.succ - (⌊b i⌋ : ℝ)
                = (x i.succ + 1) - (⌊b i⌋ : ℝ) := by
                    simp [Pi.add_apply, exercise_3_29_ray_apply]
            _ = (x i.succ - (⌊b i⌋ : ℝ)) + 1 := by ring
        have hcoeff_nonneg : 0 ≤ mixingFractionalPart b i - prev := sub_nonneg.mpr hj_prev
        rw [mixingInequalityTypeOneSumAux, mixingInequalityTypeOneSumAux, hcoord]
        linarith
      · have hcoord :
            (x + exercise_3_29_ray i.succ) j.succ - (⌊b j⌋ : ℝ) =
              x j.succ - (⌊b j⌋ : ℝ) := by
          simp [Pi.add_apply, exercise_3_29_ray_apply, hji]
        rw [mixingInequalityTypeOneSumAux, mixingInequalityTypeOneSumAux, hcoord]
        linarith

/-- Adding a successor ray
preserves the mixing-inequalities region. -/
lemma region_add_successorRay_mem
    (b : Fin n → ℚ) {x : Fin (n + 1) → ℝ} (i : Fin n)
    (hx : x ∈ region b) :
    x + exercise_3_29_ray i.succ ∈ region b := by
  rcases hx with ⟨hx0_nonneg, ⟨⟨hxZeroCover, hxZeroStart⟩, hxPositive⟩⟩
  have hhead : (x + exercise_3_29_ray i.succ) 0 = x 0 := by
    simpa using (exercise_3_29_ray_succ_head_coordinate_effect x 1 i).1
  refine ⟨?_, ?_⟩
  · -- Every successor ray fixes the head coordinate.
    rw [hhead]
    exact hx0_nonneg
  · refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro j hj_zero
        by_cases hji : j = i
        · subst j
          have hcover := hxZeroCover i hj_zero
          have hsum :
              (x + exercise_3_29_ray i.succ) 0 +
                  (x + exercise_3_29_ray i.succ) i.succ =
                x 0 + x i.succ + 1 := by
            simpa using (exercise_3_29_ray_succ_support_coordinate_effect x 1 i).1
          rw [hsum]
          linarith
        · have hcover := hxZeroCover j hj_zero
          have hsum :
              (x + exercise_3_29_ray i.succ) 0 +
                  (x + exercise_3_29_ray i.succ) j.succ =
                x 0 + x j.succ := by
            simpa [eq_comm] using
              (exercise_3_29_ray_succ_offsupport_coordinate_effect x 1 hji).1
          rw [hsum]
          exact hcover
      · intro j s hs
        cases s with
        | nil =>
            cases hs
        | cons first tail =>
            have hxZeroStart' := hxZeroStart j (first :: tail) hs
            simp [IsZeroStartMixingIndexSequence] at hs
            rcases hs with ⟨hj_zero, _hj_lt, hsMix⟩
            rcases hsMix with ⟨_hfirst_pos, _hindexChain, hfracChain⟩
            have hsum_mono :
                mixingInequalityTypeOneSum b (first :: tail) x ≤
                  mixingInequalityTypeOneSum b (first :: tail)
                    (x + exercise_3_29_ray i.succ) := by
              simpa [mixingInequalityTypeOneSum] using
                typeOneSumAux_le_add_successorRay
                  (b := b) (x := x) (i := i) (prev := 0) (s := first :: tail)
                  (fun k _hk ↦ (by simpa [mixingFractionalPart_eq_fract] using Int.fract_nonneg ((b k : ℚ) : ℝ))) hfracChain
            cases hrev : (first :: tail).reverse with
            | nil =>
                simp at hrev
            | cons last revTail =>
                have hxIneq :
                    mixingFractionalPart b last ≤
                      x 0 + mixingInequalityTypeOneSum b (first :: tail) x +
                        (1 - mixingFractionalPart b last) *
                          (x j.succ - (⌊b j⌋ : ℝ)) := by
                  simpa [typeTwoZeroStart, hrev] using hxZeroStart'
                have hlast_lt_one : mixingFractionalPart b last < 1 := by
                  simpa [mixingFractionalPart_eq_fract] using
                    Int.fract_lt_one (((b last : ℚ) : ℝ))
                have hcoeff_nonneg : 0 ≤ 1 - mixingFractionalPart b last := by
                  linarith
                by_cases hji : j = i
                · subst j
                  have hshift :
                      (x + exercise_3_29_ray i.succ) i.succ - (⌊b i⌋ : ℝ) =
                        (x i.succ - (⌊b i⌋ : ℝ)) + 1 := by
                    calc
                      (x + exercise_3_29_ray i.succ) i.succ - (⌊b i⌋ : ℝ)
                          = (x i.succ + 1) - (⌊b i⌋ : ℝ) := by
                              simp [Pi.add_apply, exercise_3_29_ray_apply]
                      _ = (x i.succ - (⌊b i⌋ : ℝ)) + 1 := by ring
                  rw [typeTwoZeroStart, hrev, hhead, hshift]
                  linarith [hxIneq, hsum_mono, hcoeff_nonneg]
                · have hshift :
                      (x + exercise_3_29_ray i.succ) j.succ - (⌊b j⌋ : ℝ) =
                        x j.succ - (⌊b j⌋ : ℝ) := by
                    simp [Pi.add_apply, exercise_3_29_ray_apply, hji]
                  rw [typeTwoZeroStart, hrev, hhead, hshift]
                  linarith [hxIneq, hsum_mono]
    · intro s hs
      rcases hxPositive s hs with ⟨hxTypeOne, hxTypeTwo⟩
      cases s with
      | nil =>
          cases hs
      | cons first tail =>
          simp [IsMixingIndexSequence] at hs
          rcases hs with ⟨_hfirst_pos, _hindexChain, hfracChain⟩
          have hsum_mono :
              mixingInequalityTypeOneSum b (first :: tail) x ≤
                mixingInequalityTypeOneSum b (first :: tail)
                  (x + exercise_3_29_ray i.succ) := by
            simpa [mixingInequalityTypeOneSum] using
              typeOneSumAux_le_add_successorRay
                (b := b) (x := x) (i := i) (prev := 0) (s := first :: tail)
                (fun k _hk ↦ (by simpa [mixingFractionalPart_eq_fract] using Int.fract_nonneg ((b k : ℚ) : ℝ))) hfracChain
          constructor
          · cases hrev : (first :: tail).reverse with
            | nil =>
                simp at hrev
            | cons last revTail =>
                have hxTypeOne' :
                    mixingFractionalPart b last ≤
                      x 0 + mixingInequalityTypeOneSum b (first :: tail) x := by
                  simpa [typeOne, hrev] using hxTypeOne
                rw [typeOne, hrev, hhead]
                linarith [hxTypeOne', hsum_mono]
          · cases hrev : (first :: tail).reverse with
            | nil =>
                simp at hrev
            | cons last revTail =>
                have hxTypeTwo' :
                    mixingFractionalPart b last ≤
                      x 0 + mixingInequalityTypeOneSum b (first :: tail) x +
                        (1 - mixingFractionalPart b last) *
                          (x first.succ - (⌊b first⌋ : ℝ)) := by
                  simpa [typeTwo, hrev] using hxTypeTwo
                have hlast_lt_one : mixingFractionalPart b last < 1 := by
                  simpa [mixingFractionalPart_eq_fract] using
                    Int.fract_lt_one (((b last : ℚ) : ℝ))
                have hcoeff_nonneg : 0 ≤ 1 - mixingFractionalPart b last := by
                  linarith
                by_cases hfirst : first = i
                · subst first
                  have hshift :
                      (x + exercise_3_29_ray i.succ) i.succ - (⌊b i⌋ : ℝ) =
                        (x i.succ - (⌊b i⌋ : ℝ)) + 1 := by
                    calc
                      (x + exercise_3_29_ray i.succ) i.succ - (⌊b i⌋ : ℝ)
                          = (x i.succ + 1) - (⌊b i⌋ : ℝ) := by
                              simp [Pi.add_apply, exercise_3_29_ray_apply]
                      _ = (x i.succ - (⌊b i⌋ : ℝ)) + 1 := by ring
                  have hgoal :
                      mixingFractionalPart b last ≤
                        (x + exercise_3_29_ray i.succ) 0 +
                          mixingInequalityTypeOneSum b (i :: tail)
                            (x + exercise_3_29_ray i.succ) +
                          (1 - mixingFractionalPart b last) *
                            ((x + exercise_3_29_ray i.succ) i.succ - (⌊b i⌋ : ℝ)) := by
                    rw [hhead, hshift]
                    linarith [hxTypeTwo', hsum_mono, hcoeff_nonneg]
                  simpa [typeTwo, hrev] using hgoal
                · have hshift :
                      (x + exercise_3_29_ray i.succ) first.succ - (⌊b first⌋ : ℝ) =
                        x first.succ - (⌊b first⌋ : ℝ) := by
                    simp [Pi.add_apply, exercise_3_29_ray_apply, hfirst]
                  have hgoal :
                      mixingFractionalPart b last ≤
                        (x + exercise_3_29_ray i.succ) 0 +
                          mixingInequalityTypeOneSum b (first :: tail)
                            (x + exercise_3_29_ray i.succ) +
                          (1 - mixingFractionalPart b last) *
                            ((x + exercise_3_29_ray i.succ) first.succ - (⌊b first⌋ : ℝ)) := by
                    rw [hhead, hshift]
                    linarith [hxTypeTwo', hsum_mono]
                  simpa [typeTwo, hrev] using hgoal

/-- Every point of the
mixing-inequalities region already satisfies the mixing relaxation. -/
lemma region_subset_relaxation
    (b : Fin n → ℚ) :
    region b ⊆ exercise_3_29_polyhedron (fun i : Fin n ↦ (b i : ℝ)) := by
  intro x hx
  rcases hx with ⟨hx0_nonneg, ⟨⟨hxZeroCover, _hxZeroStart⟩, hxPositive⟩⟩
  rw [mem_exercise_3_29_polyhedron_iff]
  refine ⟨hx0_nonneg, ?_⟩
  intro i
  by_cases hfi_zero : mixingFractionalPart b i = 0
  · exact hxZeroCover i hfi_zero
  · have hfi_nonneg : 0 ≤ mixingFractionalPart b i := (by simpa [mixingFractionalPart_eq_fract] using Int.fract_nonneg ((b i : ℚ) : ℝ))
    have hfi_pos : 0 < mixingFractionalPart b i := by
      exact lt_of_le_of_ne hfi_nonneg (by simpa [eq_comm] using hfi_zero)
    have hs : IsMixingIndexSequence b [i] := by
      simpa [IsMixingIndexSequence, mixingFractionalPart_eq_fract] using hfi_pos
    have hxTypeTwo : typeTwo b [i] x := (hxPositive [i] hs).2
    have hxTypeTwo' :
        mixingFractionalPart b i ≤
          x 0 + mixingInequalityTypeOneSum b [i] x +
            (1 - mixingFractionalPart b i) * (x i.succ - (⌊b i⌋ : ℝ)) := by
      simpa [typeTwo] using hxTypeTwo
    have hsum_single :
        mixingInequalityTypeOneSum b [i] x =
          mixingFractionalPart b i * (x i.succ - (⌊b i⌋ : ℝ)) := by
      simp [mixingInequalityTypeOneSum, mixingInequalityTypeOneSumAux]
    have hsrc :
        mixingFractionalPart b i ≤
          x 0 + (mixingFractionalPart b i) * (x i.succ - (⌊b i⌋ : ℝ)) +
            (1 - mixingFractionalPart b i) * (x i.succ - (⌊b i⌋ : ℝ)) := by
      rw [hsum_single] at hxTypeTwo'
      simpa using hxTypeTwo'
    have hfloor :
        (b i : ℝ) = (⌊b i⌋ : ℝ) + mixingFractionalPart b i := by
      simpa [mixingFractionalPart_eq_fract] using (Int.floor_add_fract (b i : ℝ)).symm
    linarith

/-- Iterating a unit-step
translation yields every natural multiple of the same direction. -/
private lemma add_nat_smul_mem_of_unitStep
    {Q : Set (Fin (n + 1) → ℝ)} {r y : Fin (n + 1) → ℝ}
    (hy : y ∈ Q) (hstep : ∀ {z}, z ∈ Q → z + r ∈ Q) :
    ∀ m : ℕ, y + (m : ℝ) • r ∈ Q
  | 0 => by
      -- The zero multiple gives back the starting point.
      simpa
  | m + 1 => by
      -- Rewrite the next multiple as one more unit step from the inductive translate.
      have hm : y + (m : ℝ) • r ∈ Q := add_nat_smul_mem_of_unitStep hy hstep m
      have hnext : (y + (m : ℝ) • r) + r ∈ Q := hstep hm
      convert hnext using 1
      ext j
      simp [Nat.cast_add, add_smul, Pi.add_apply]
      ring

/-- Convexity upgrades a
unit-step closure property to every nonnegative real multiple of the same direction. -/
private lemma add_nonneg_smul_mem_of_unitStep
    {Q : Set (Fin (n + 1) → ℝ)} {r y : Fin (n + 1) → ℝ}
    (hconv : Convex ℝ Q) (hy : y ∈ Q) (hstep : ∀ {z}, z ∈ Q → z + r ∈ Q)
    {a : ℝ} (ha : 0 ≤ a) :
    y + a • r ∈ Q := by
  let mZ : ℤ := Int.floor a
  let m : ℕ := Int.toNat mZ
  let t : ℝ := Int.fract a
  have hmZ_nonneg : 0 ≤ mZ := by
    dsimp [mZ]
    exact Int.floor_nonneg.mpr ha
  have hm_cast : (m : ℝ) = (mZ : ℝ) := by
    dsimp [m]
    exact_mod_cast (Int.toNat_of_nonneg hmZ_nonneg)
  have hy_m : y + (m : ℝ) • r ∈ Q := add_nat_smul_mem_of_unitStep hy hstep m
  have hy_m_succ : y + ((m + 1 : ℕ) : ℝ) • r ∈ Q :=
    add_nat_smul_mem_of_unitStep hy hstep (m + 1)
  have ht_nonneg : 0 ≤ t := by
    dsimp [t]
    exact Int.fract_nonneg a
  have ht_le_one : t ≤ 1 := by
    dsimp [t]
    exact (Int.fract_lt_one a).le
  have hcomb :
      (1 - t) • (y + (m : ℝ) • r) + t • (y + ((m + 1 : ℕ) : ℝ) • r) ∈ Q := by
    exact hconv hy_m hy_m_succ (sub_nonneg.mpr ht_le_one) ht_nonneg (by ring)
  have hfloor_fract :
      a = (m : ℝ) + t := by
    calc
      a = (Int.floor a : ℝ) + Int.fract a := by simpa using (Int.floor_add_fract a).symm
      _ = (m : ℝ) + t := by simp [mZ, t, hm_cast]
  convert hcomb using 1
  ext j
  simp [Pi.add_apply, Pi.smul_apply]
  rw [hfloor_fract]
  ring

/-- A convex set closed under
each successor unit ray is also closed under a finite sum of nonnegative successor-ray multiples. -/
private lemma add_sum_nonneg_smul_successorRays_mem
    {Q : Set (Fin (n + 1) → ℝ)} (hconv : Convex ℝ Q) {y : Fin (n + 1) → ℝ}
    (hy : y ∈ Q) (hstep : ∀ {z : Fin (n + 1) → ℝ} (i : Fin n), z ∈ Q →
      z + exercise_3_29_ray i.succ ∈ Q)
    (δ : Fin n → ℝ) (hδ : ∀ i : Fin n, 0 ≤ δ i) :
    y + (∑ i : Fin n, δ i • exercise_3_29_ray i.succ) ∈ Q := by
  classical
  -- Accumulate the nonnegative successor-ray shifts one coordinate at a time.
  let raySum : Finset (Fin n) → Fin (n + 1) → ℝ :=
    fun s ↦ Finset.sum s (fun i ↦ δ i • exercise_3_29_ray i.succ)
  have hacc (s : Finset (Fin n)) :
      y + raySum s ∈ Q := by
    induction s using Finset.induction_on with
    | empty =>
        simpa [raySum] using hy
    | @insert i s hi hs =>
        have hs_mem : y + raySum s ∈ Q := hs
        have hnext :
            (y + raySum s) + δ i • exercise_3_29_ray i.succ ∈ Q := by
          -- Use the one-ray closure lemma at the accumulated translate.
          exact add_nonneg_smul_mem_of_unitStep hconv hs_mem (hstep i) (hδ i)
        convert hnext using 1
        ext j
        simp [raySum, Finset.sum_insert, hi, Pi.add_apply, add_assoc, add_left_comm, add_comm]
  simpa [raySum] using hacc Finset.univ

/-- The sum of successor-ray
multiples vanishes at the zeroth coordinate. -/
private lemma successorRaySum_apply_zero
    (δ : Fin n → ℝ) :
    (∑ i : Fin n, δ i • exercise_3_29_ray i.succ) 0 = 0 := by
  -- Every successor ray has zeroth coordinate `0`.
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _hi
  have hsucc_ne_zero : ¬ (i.succ : Fin (n + 1)) = 0 := by
    simp
  have hzero_ne_succ : ¬ (0 : Fin (n + 1)) = i.succ := by
    simpa [eq_comm] using hsucc_ne_zero
  rw [Pi.smul_apply, exercise_3_29_ray_apply, ite_eq_right hsucc_ne_zero, ite_eq_right hzero_ne_succ]
  ring

/-- The successor-ray sum
recovers the chosen coefficient on each successor coordinate. -/
private lemma successorRaySum_apply_succ
    (δ : Fin n → ℝ) (j : Fin n) :
    (∑ i : Fin n, δ i • exercise_3_29_ray i.succ) j.succ = δ j := by
  -- Only the `j`-th successor ray contributes at coordinate `j.succ`.
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · have hsucc_ne_zero : ¬ (j.succ : Fin (n + 1)) = 0 := by
      simp
    rw [Pi.smul_apply, exercise_3_29_ray_apply, ite_eq_right hsucc_ne_zero, ite_eq_left rfl]
    ring
  · intro i _hi hij
    have hsucc_ne_zero : ¬ (i.succ : Fin (n + 1)) = 0 := by
      simp
    have hs : ¬ (j.succ : Fin (n + 1)) = i.succ := by
      intro h
      apply hij
      simpa [eq_comm] using h
    rw [Pi.smul_apply, exercise_3_29_ray_apply, ite_eq_right hsucc_ne_zero, ite_eq_right hs]
    ring
  · intro hj
    simp at hj

/-- Affine combinations
distribute through the shifted type-one sum because the coefficients add to `1`. -/
private lemma typeOneSumAux_affineCombination
    (b : Fin n → ℚ) (a c : ℝ) (hac : a + c = 1)
    (x y : Fin (n + 1) → ℝ) :
    ∀ prev : ℝ, ∀ s : List (Fin n),
      mixingInequalityTypeOneSumAux b (a • x + c • y) prev s =
        a * mixingInequalityTypeOneSumAux b x prev s +
          c * mixingInequalityTypeOneSumAux b y prev s
  | prev, s => by
      induction s generalizing prev with
      | nil =>
          -- The empty selected list contributes no shifted sum on either side.
          simp [mixingInequalityTypeOneSumAux]
      | cons i is ih =>
          have hshift :
              (a • x + c • y) i.succ - (⌊b i⌋ : ℝ) =
                a * (x i.succ - (⌊b i⌋ : ℝ)) + c * (y i.succ - (⌊b i⌋ : ℝ)) := by
            -- The shifted selected coordinate is affine because the weights add to `1`.
            rw [show (a • x + c • y) i.succ = a * x i.succ + c * y i.succ by
              simp [Pi.smul_apply, Pi.add_apply]]
            have hfloor :
                ((⌊b i⌋ : ℝ)) = a * (⌊b i⌋ : ℝ) + c * (⌊b i⌋ : ℝ) := by
              calc
                ((⌊b i⌋ : ℝ)) = (1 : ℝ) * (⌊b i⌋ : ℝ) := by ring
                _ = (a + c) * (⌊b i⌋ : ℝ) := by rw [hac]
                _ = a * (⌊b i⌋ : ℝ) + c * (⌊b i⌋ : ℝ) := by ring
            linarith
          -- After rewriting the head shifted coordinate, the recursive tail is exactly the
          -- induction hypothesis at the new base level `mixingFractionalPart b i`.
          rw [mixingInequalityTypeOneSumAux, hshift, ih, mixingInequalityTypeOneSumAux,
            mixingInequalityTypeOneSumAux]
          ring

/-- The full mixing
inequalities region is convex. -/
lemma convex_region
    (b : Fin n → ℚ) :
    Convex ℝ (region b) := by
  intro x hx y hy a c ha hc hac
  rcases hx with ⟨hx0_nonneg, ⟨⟨hxZeroCover, hxZeroStart⟩, hxPositive⟩⟩
  rcases hy with ⟨hy0_nonneg, ⟨⟨hyZeroCover, hyZeroStart⟩, hyPositive⟩⟩
  refine ⟨?_, ?_⟩
  · -- The zeroth coordinate is an affine combination of nonnegative values.
    have hhead : (a • x + c • y) 0 = a * x 0 + c * y 0 := by
      simp [Pi.smul_apply, Pi.add_apply]
    rw [hhead]
    exact add_nonneg (mul_nonneg ha hx0_nonneg) (mul_nonneg hc hy0_nonneg)
  · refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro i hi_zero
        -- The zero-cover family is affine-linear coordinatewise.
        have hxCover := hxZeroCover i hi_zero
        have hyCover := hyZeroCover i hi_zero
        have hhead : (a • x + c • y) 0 = a * x 0 + c * y 0 := by
          simp [Pi.smul_apply, Pi.add_apply]
        have hsucc : (a • x + c • y) i.succ = a * x i.succ + c * y i.succ := by
          simp [Pi.smul_apply, Pi.add_apply]
        rw [hhead, hsucc]
        have hweighted :
            a * (b i : ℝ) + c * (b i : ℝ) ≤
              a * (x 0 + x i.succ) + c * (y 0 + y i.succ) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hxCover ha)
            (mul_le_mul_of_nonneg_left hyCover hc)
        have hleft : a * (b i : ℝ) + c * (b i : ℝ) = (b i : ℝ) := by
          rw [← add_mul, hac, one_mul]
        have hright :
            a * (x 0 + x i.succ) + c * (y 0 + y i.succ) =
              a * x 0 + c * y 0 + (a * x i.succ + c * y i.succ) := by
          ring
        rw [hleft, hright] at hweighted
        exact hweighted
      · intro i s hs
        -- The zero-start family stays affine because the shifted sum and correction term do.
        have hxIneq := hxZeroStart i s hs
        have hyIneq := hyZeroStart i s hs
        cases hrev : s.reverse with
        | nil =>
            simp [typeTwoZeroStart, hrev]
        | cons last revTail =>
            rw [typeTwoZeroStart, hrev] at hxIneq hyIneq ⊢
            have hsum :
                mixingInequalityTypeOneSum b s (a • x + c • y) =
                  a * mixingInequalityTypeOneSum b s x + c * mixingInequalityTypeOneSum b s y := by
              simpa [mixingInequalityTypeOneSum] using
                typeOneSumAux_affineCombination b a c hac x y 0 s
            have hhead : (a • x + c • y) 0 = a * x 0 + c * y 0 := by
              simp [Pi.smul_apply, Pi.add_apply]
            have hsucc : (a • x + c • y) i.succ = a * x i.succ + c * y i.succ := by
              simp [Pi.smul_apply, Pi.add_apply]
            have hshift :
                (a • x + c • y) i.succ - (⌊b i⌋ : ℝ) =
                  a * (x i.succ - (⌊b i⌋ : ℝ)) + c * (y i.succ - (⌊b i⌋ : ℝ)) := by
              have hc_eq : c = 1 - a := by linarith
              rw [hsucc, hc_eq]
              ring
            rw [hsum, hhead, hshift]
            have hweighted :
                a * mixingFractionalPart b last + c * mixingFractionalPart b last ≤
                  a * (x 0 + mixingInequalityTypeOneSum b s x +
                    (1 - mixingFractionalPart b last) * (x i.succ - (⌊b i⌋ : ℝ))) +
                  c * (y 0 + mixingInequalityTypeOneSum b s y +
                    (1 - mixingFractionalPart b last) * (y i.succ - (⌊b i⌋ : ℝ))) := by
              exact add_le_add
                (mul_le_mul_of_nonneg_left hxIneq ha)
                (mul_le_mul_of_nonneg_left hyIneq hc)
            have hleft :
                a * mixingFractionalPart b last + c * mixingFractionalPart b last =
                  mixingFractionalPart b last := by
              rw [← add_mul, hac, one_mul]
            have hright :
                a * (x 0 + mixingInequalityTypeOneSum b s x +
                    (1 - mixingFractionalPart b last) * (x i.succ - (⌊b i⌋ : ℝ))) +
                  c * (y 0 + mixingInequalityTypeOneSum b s y +
                    (1 - mixingFractionalPart b last) * (y i.succ - (⌊b i⌋ : ℝ))) =
                  a * x 0 + c * y 0 +
                    (a * mixingInequalityTypeOneSum b s x + c * mixingInequalityTypeOneSum b s y) +
                    ((1 - mixingFractionalPart b last) *
                      (a * (x i.succ - (⌊b i⌋ : ℝ)) + c * (y i.succ - (⌊b i⌋ : ℝ)))) := by
              ring
            rw [hleft, hright] at hweighted
            simpa [mul_add, add_assoc, add_left_comm, add_comm, left_distrib, right_distrib] using
              hweighted
    · intro s hs
      -- The positive-start families are the same affine calculation without the zero-start owner.
      rcases hxPositive s hs with ⟨hxTypeOne, hxTypeTwo⟩
      rcases hyPositive s hs with ⟨hyTypeOne, hyTypeTwo⟩
      constructor
      · cases s with
        | nil =>
            cases hs
        | cons first tail =>
            cases hrev : (first :: tail).reverse with
            | nil =>
                simp at hrev
            | cons last revTail =>
                rw [typeOne, hrev] at hxTypeOne hyTypeOne ⊢
                have hsum :
                    mixingInequalityTypeOneSum b (first :: tail) (a • x + c • y) =
                      a * mixingInequalityTypeOneSum b (first :: tail) x +
                        c * mixingInequalityTypeOneSum b (first :: tail) y := by
                  simpa [mixingInequalityTypeOneSum] using
                    typeOneSumAux_affineCombination b a c hac x y 0
                      (first :: tail)
                have hhead : (a • x + c • y) 0 = a * x 0 + c * y 0 := by
                  simp [Pi.smul_apply, Pi.add_apply]
                rw [hsum, hhead]
                have hweighted :
                    a * mixingFractionalPart b last + c * mixingFractionalPart b last ≤
                      a * (x 0 + mixingInequalityTypeOneSum b (first :: tail) x) +
                        c * (y 0 + mixingInequalityTypeOneSum b (first :: tail) y) := by
                  exact add_le_add
                    (mul_le_mul_of_nonneg_left hxTypeOne ha)
                    (mul_le_mul_of_nonneg_left hyTypeOne hc)
                have hleft :
                    a * mixingFractionalPart b last + c * mixingFractionalPart b last =
                      mixingFractionalPart b last := by
                  rw [← add_mul, hac, one_mul]
                have hright :
                    a * (x 0 + mixingInequalityTypeOneSum b (first :: tail) x) +
                      c * (y 0 + mixingInequalityTypeOneSum b (first :: tail) y) =
                      a * x 0 + c * y 0 +
                        (a * mixingInequalityTypeOneSum b (first :: tail) x +
                          c * mixingInequalityTypeOneSum b (first :: tail) y) := by
                  ring
                rw [hleft, hright] at hweighted
                simpa [add_assoc, add_left_comm, add_comm] using hweighted
      · cases s with
        | nil =>
            cases hs
        | cons first tail =>
            cases hrev : (first :: tail).reverse with
            | nil =>
                simp at hrev
            | cons last revTail =>
                have hxTypeTwo' :
                    mixingFractionalPart b last ≤
                      x 0 + mixingInequalityTypeOneSum b (first :: tail) x +
                        (1 - mixingFractionalPart b last) * (x first.succ - (⌊b first⌋ : ℝ)) := by
                  simpa [typeTwo, hrev] using hxTypeTwo
                have hyTypeTwo' :
                    mixingFractionalPart b last ≤
                      y 0 + mixingInequalityTypeOneSum b (first :: tail) y +
                        (1 - mixingFractionalPart b last) * (y first.succ - (⌊b first⌋ : ℝ)) := by
                  simpa [typeTwo, hrev] using hyTypeTwo
                have hsum :
                    mixingInequalityTypeOneSum b (first :: tail) (a • x + c • y) =
                      a * mixingInequalityTypeOneSum b (first :: tail) x +
                        c * mixingInequalityTypeOneSum b (first :: tail) y := by
                  simpa [mixingInequalityTypeOneSum] using
                    typeOneSumAux_affineCombination b a c hac x y 0
                      (first :: tail)
                have hhead : (a • x + c • y) 0 = a * x 0 + c * y 0 := by
                  simp [Pi.smul_apply, Pi.add_apply]
                have hsucc :
                    (a • x + c • y) first.succ = a * x first.succ + c * y first.succ := by
                  simp [Pi.smul_apply, Pi.add_apply]
                have hshift :
                    (a • x + c • y) first.succ - (⌊b first⌋ : ℝ) =
                      a * (x first.succ - (⌊b first⌋ : ℝ)) +
                        c * (y first.succ - (⌊b first⌋ : ℝ)) := by
                  have hc_eq : c = 1 - a := by linarith
                  rw [hsucc, hc_eq]
                  ring
                have hgoal :
                    mixingFractionalPart b last ≤
                      (a • x + c • y) 0 +
                        mixingInequalityTypeOneSum b (first :: tail) (a • x + c • y) +
                        (1 - mixingFractionalPart b last) *
                          ((a • x + c • y) first.succ - (⌊b first⌋ : ℝ)) := by
                  rw [hsum, hhead, hshift]
                  have hweighted :
                      a * mixingFractionalPart b last + c * mixingFractionalPart b last ≤
                        a * (x 0 + mixingInequalityTypeOneSum b (first :: tail) x +
                          (1 - mixingFractionalPart b last) *
                            (x first.succ - (⌊b first⌋ : ℝ))) +
                        c * (y 0 + mixingInequalityTypeOneSum b (first :: tail) y +
                          (1 - mixingFractionalPart b last) *
                            (y first.succ - (⌊b first⌋ : ℝ))) := by
                    exact add_le_add
                      (mul_le_mul_of_nonneg_left hxTypeTwo' ha)
                      (mul_le_mul_of_nonneg_left hyTypeTwo' hc)
                  have hleft :
                      a * mixingFractionalPart b last + c * mixingFractionalPart b last =
                        mixingFractionalPart b last := by
                    rw [← add_mul, hac, one_mul]
                  have hright :
                      a * (x 0 + mixingInequalityTypeOneSum b (first :: tail) x +
                          (1 - mixingFractionalPart b last) *
                            (x first.succ - (⌊b first⌋ : ℝ))) +
                        c * (y 0 + mixingInequalityTypeOneSum b (first :: tail) y +
                          (1 - mixingFractionalPart b last) *
                            (y first.succ - (⌊b first⌋ : ℝ))) =
                        a * x 0 + c * y 0 +
                          (a * mixingInequalityTypeOneSum b (first :: tail) x +
                            c * mixingInequalityTypeOneSum b (first :: tail) y) +
                          ((1 - mixingFractionalPart b last) *
                            (a * (x first.succ - (⌊b first⌋ : ℝ)) +
                              c * (y first.succ - (⌊b first⌋ : ℝ)))) := by
                    ring
                  linarith [hweighted, hleft, hright]
                simpa [typeTwo, hrev] using hgoal
/-
  intro x hx y hy a c ha hc hac
  rcases hx with ⟨hx0_nonneg, ⟨hxZeroCover, hxZeroStart⟩, hxPositive⟩
  rcases hy with ⟨hy0_nonneg, ⟨hyZeroCover, hyZeroStart⟩, hyPositive⟩
  refine ⟨?_, ?_, ?_⟩
  · have hhead :
        (a • x + c • y) 0 = a * x 0 + c * y 0 := by
      simp [Pi.smul_apply, Pi.add_apply]
    rw [hhead]
    exact add_nonneg (mul_nonneg ha hx0_nonneg) (mul_nonneg hc hy0_nonneg)
  · refine ⟨?_, ?_⟩
    · intro i hi_zero
      have hxCover := hxZeroCover i hi_zero
      have hyCover := hyZeroCover i hi_zero
      have hhead :
          (a • x + c • y) 0 = a * x 0 + c * y 0 := by
        simp [Pi.smul_apply, Pi.add_apply]
      have hsucc :
          (a • x + c • y) i.succ = a * x i.succ + c * y i.succ := by
        simp [Pi.smul_apply, Pi.add_apply]
      rw [hhead, hsucc]
      have hweighted :
          a * (b i : ℝ) + c * (b i : ℝ) ≤
            a * (x 0 + x i.succ) + c * (y 0 + y i.succ) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hxCover ha)
          (mul_le_mul_of_nonneg_left hyCover hc)
      have hleft : a * (b i : ℝ) + c * (b i : ℝ) = (b i : ℝ) := by
        rw [← add_mul, hac, one_mul]
      have hright :
          a * (x 0 + x i.succ) + c * (y 0 + y i.succ) =
            a * x 0 + c * y 0 + (a * x i.succ + c * y i.succ) := by
        ring
      rw [hleft, hright] at hweighted
      exact hweighted
    · intro i s hs
      have hxIneq := hxZeroStart i s hs
      have hyIneq := hyZeroStart i s hs
      cases hrev : s.reverse with
      | nil =>
          simp [typeTwoZeroStart, hrev]
      | cons last revTail =>
          rw [typeTwoZeroStart, hrev] at hxIneq hyIneq ⊢
          have hsum :
              mixingInequalityTypeOneSum b s (a • x + c • y) =
                a * mixingInequalityTypeOneSum b s x + c * mixingInequalityTypeOneSum b s y := by
            simpa [mixingInequalityTypeOneSum] using
              typeOneSumAux_affineCombination b a c hac x y 0 s
          have hhead :
              (a • x + c • y) 0 = a * x 0 + c * y 0 := by
            simp [Pi.smul_apply, Pi.add_apply]
          have hshift :
              (a • x + c • y) i.succ - (⌊b i⌋ : ℝ) =
                a * (x i.succ - (⌊b i⌋ : ℝ)) + c * (y i.succ - (⌊b i⌋ : ℝ)) := by
            rw [show (a • x + c • y) i.succ = a * x i.succ + c * y i.succ by
              simp [Pi.smul_apply, Pi.add_apply]]
            rw [hac]
            ring
          rw [hsum, hhead, hshift]
          have hweighted :
              a * mixingFractionalPart b last + c * mixingFractionalPart b last ≤
                a * (x 0 + mixingInequalityTypeOneSum b s x +
                  (1 - mixingFractionalPart b last) * (x i.succ - (⌊b i⌋ : ℝ))) +
                c * (y 0 + mixingInequalityTypeOneSum b s y +
                  (1 - mixingFractionalPart b last) * (y i.succ - (⌊b i⌋ : ℝ))) := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left hxIneq ha)
              (mul_le_mul_of_nonneg_left hyIneq hc)
          have hleft : a * mixingFractionalPart b last + c * mixingFractionalPart b last =
              mixingFractionalPart b last := by
            rw [← add_mul, hac, one_mul]
          have hright :
              a * (x 0 + mixingInequalityTypeOneSum b s x +
                  (1 - mixingFractionalPart b last) * (x i.succ - (⌊b i⌋ : ℝ))) +
                c * (y 0 + mixingInequalityTypeOneSum b s y +
                  (1 - mixingFractionalPart b last) * (y i.succ - (⌊b i⌋ : ℝ))) =
                a * x 0 + c * y 0 +
                  (a * mixingInequalityTypeOneSum b s x + c * mixingInequalityTypeOneSum b s y) +
                  ((1 - mixingFractionalPart b last) *
                    (a * (x i.succ - (⌊b i⌋ : ℝ)) + c * (y i.succ - (⌊b i⌋ : ℝ)))) := by
            ring
          rw [hleft, hright] at hweighted
          simpa [mul_add, add_assoc, add_left_comm, add_comm, left_distrib, right_distrib] using
            hweighted
  · intro s hs
    rcases hxPositive s hs with ⟨hxTypeOne, hxTypeTwo⟩
    rcases hyPositive s hs with ⟨hyTypeOne, hyTypeTwo⟩
    constructor
    · cases s with
      | nil =>
          cases hs
      | cons first tail =>
          cases hrev : (first :: tail).reverse with
          | nil =>
              simp at hrev
          | cons last revTail =>
              rw [typeOne, hrev] at hxTypeOne hyTypeOne ⊢
              have hsum :
                  mixingInequalityTypeOneSum b (first :: tail) (a • x + c • y) =
                    a * mixingInequalityTypeOneSum b (first :: tail) x +
                      c * mixingInequalityTypeOneSum b (first :: tail) y := by
                simpa [mixingInequalityTypeOneSum] using
                  typeOneSumAux_affineCombination b a c hac x y 0
                    (first :: tail)
              have hhead :
                  (a • x + c • y) 0 = a * x 0 + c * y 0 := by
                simp [Pi.smul_apply, Pi.add_apply]
              rw [hsum, hhead]
              have hweighted :
                  a * mixingFractionalPart b last + c * mixingFractionalPart b last ≤
                    a * (x 0 + mixingInequalityTypeOneSum b (first :: tail) x) +
                      c * (y 0 + mixingInequalityTypeOneSum b (first :: tail) y) := by
                exact add_le_add
                  (mul_le_mul_of_nonneg_left hxTypeOne ha)
                  (mul_le_mul_of_nonneg_left hyTypeOne hc)
              have hleft : a * mixingFractionalPart b last + c * mixingFractionalPart b last =
                  mixingFractionalPart b last := by
                rw [← add_mul, hac, one_mul]
              have hright :
                  a * (x 0 + mixingInequalityTypeOneSum b (first :: tail) x) +
                    c * (y 0 + mixingInequalityTypeOneSum b (first :: tail) y) =
                    a * x 0 + c * y 0 +
                      (a * mixingInequalityTypeOneSum b (first :: tail) x +
                        c * mixingInequalityTypeOneSum b (first :: tail) y) := by
                ring
              rw [hleft, hright] at hweighted
              simpa [add_assoc, add_left_comm, add_comm] using hweighted
    · cases s with
      | nil =>
          cases hs
      | cons first tail =>
          cases hrev : (first :: tail).reverse with
          | nil =>
              simp at hrev
          | cons last revTail =>
              rw [typeTwo, hrev] at hxTypeTwo hyTypeTwo ⊢
              have hsum :
                  mixingInequalityTypeOneSum b (first :: tail) (a • x + c • y) =
                    a * mixingInequalityTypeOneSum b (first :: tail) x +
                      c * mixingInequalityTypeOneSum b (first :: tail) y := by
                simpa [mixingInequalityTypeOneSum] using
                  typeOneSumAux_affineCombination b a c hac x y 0
                    (first :: tail)
              have hhead :
                  (a • x + c • y) 0 = a * x 0 + c * y 0 := by
                simp [Pi.smul_apply, Pi.add_apply]
              have hshift :
                  (a • x + c • y) first.succ - (⌊b first⌋ : ℝ) =
                    a * (x first.succ - (⌊b first⌋ : ℝ)) +
                      c * (y first.succ - (⌊b first⌋ : ℝ)) := by
                rw [show (a • x + c • y) first.succ = a * x first.succ + c * y first.succ by
                  simp [Pi.smul_apply, Pi.add_apply]]
                rw [hac]
                ring
              rw [hsum, hhead, hshift]
              have hweighted :
                  a * mixingFractionalPart b last + c * mixingFractionalPart b last ≤
                    a * (x 0 + mixingInequalityTypeOneSum b (first :: tail) x +
                      (1 - mixingFractionalPart b last) * (x first.succ - (⌊b first⌋ : ℝ))) +
                    c * (y 0 + mixingInequalityTypeOneSum b (first :: tail) y +
                      (1 - mixingFractionalPart b last) * (y first.succ - (⌊b first⌋ : ℝ))) := by
                exact add_le_add
                  (mul_le_mul_of_nonneg_left hxTypeTwo ha)
                  (mul_le_mul_of_nonneg_left hyTypeTwo hc)
              have hleft : a * mixingFractionalPart b last + c * mixingFractionalPart b last =
                  mixingFractionalPart b last := by
                rw [← add_mul, hac, one_mul]
              have hright :
                  a * (x 0 + mixingInequalityTypeOneSum b (first :: tail) x +
                      (1 - mixingFractionalPart b last) * (x first.succ - (⌊b first⌋ : ℝ))) +
                    c * (y 0 + mixingInequalityTypeOneSum b (first :: tail) y +
                      (1 - mixingFractionalPart b last) * (y first.succ - (⌊b first⌋ : ℝ))) =
                    a * x 0 + c * y 0 +
                      (a * mixingInequalityTypeOneSum b (first :: tail) x +
                        c * mixingInequalityTypeOneSum b (first :: tail) y) +
                      ((1 - mixingFractionalPart b last) *
                        (a * (x first.succ - (⌊b first⌋ : ℝ)) +
                          c * (y first.succ - (⌊b first⌋ : ℝ)))) := by
                ring
              rw [hleft, hright] at hweighted
              simpa [mul_add, add_assoc, add_left_comm, add_comm, left_distrib, right_distrib]
                using hweighted
-/

/-- Every mixed-integer
generator already lies in the full mixing-inequalities region. -/
lemma mixingSet_subset_region
    (b : Fin n → ℚ) :
    mixingSet b ⊆ region b := by
  intro x hx
  rw [mem_mixingSet_iff_forall] at hx
  rcases hx with ⟨hx0_nonneg, htail, hcover⟩
  let mZ : ℤ := ⌊x 0⌋
  let m : ℕ := Int.toNat mZ
  let c : ℝ := Int.fract (x 0)
  let y : Fin (n + 1) → ℝ := Fin.cases c (fun i : Fin n ↦ x i.succ + (mZ : ℝ))
  have hmZ_nonneg : 0 ≤ mZ := by
    dsimp [mZ]
    exact Int.floor_nonneg.mpr hx0_nonneg
  have hm_cast : (m : ℝ) = (mZ : ℝ) := by
    dsimp [m]
    exact_mod_cast (Int.toNat_of_nonneg hmZ_nonneg)
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]
    exact Int.fract_nonneg (x 0)
  have hc_lt_one : c < 1 := by
    dsimp [c]
    exact Int.fract_lt_one (x 0)
  have hx0_eq : x 0 = (mZ : ℝ) + c := by
    simpa [mZ, c] using (Int.floor_add_fract (x 0)).symm
  have hdom :
      ∀ i : Fin n, sliceWitness b c i.succ ≤ y i.succ := by
    intro i
    rcases htail i with ⟨zi, hzi⟩
    have hcover' : (b i : ℝ) ≤ c + y i.succ := by
      calc
        (b i : ℝ) ≤ x 0 + x i.succ := hcover i
        _ = (mZ : ℝ) + c + x i.succ := by rw [hx0_eq]
        _ = c + y i.succ := by simp [y, add_assoc, add_left_comm, add_comm]
    have hyi :
        y i.succ = ((zi + mZ : ℤ) : ℝ) := by
      simp [y, hzi]
    have hsub : (b i : ℝ) - c ≤ ((zi + mZ : ℤ) : ℝ) := by
      rw [hyi] at hcover'
      linarith
    have hceil_le : ⌈(b i : ℝ) - c⌉ ≤ zi + mZ := Int.ceil_le.mpr hsub
    have hceil_le_real :
        ((⌈(b i : ℝ) - c⌉ : ℤ) : ℝ) ≤ y i.succ := by
      have : (((⌈(b i : ℝ) - c⌉ : ℤ) : ℝ) ≤ ((zi + mZ : ℤ) : ℝ)) := by
        exact_mod_cast hceil_le
      simpa [hyi] using this
    simpa [sliceWitness] using hceil_le_real
  have hy_region :
      y ∈ region b := by
    have hwitness :
        sliceWitness b c ∈ region b :=
      sliceWitness_mem_region b hc_nonneg hc_lt_one
    have hδ_nonneg :
        ∀ i : Fin n, 0 ≤ y i.succ - sliceWitness b c i.succ := by
      intro i
      exact sub_nonneg.mpr (hdom i)
    have htranslate :
        sliceWitness b c +
            ∑ i : Fin n, (y i.succ - sliceWitness b c i.succ) •
              exercise_3_29_ray i.succ ∈
          region b := by
      exact
        add_sum_nonneg_smul_successorRays_mem
          (hconv := convex_region b)
          hwitness
          (fun {z} i hz ↦ region_add_successorRay_mem b i hz)
          (fun i ↦ y i.succ - sliceWitness b c i.succ)
          (fun i ↦ hδ_nonneg i)
    have hy_eq :
        sliceWitness b c +
            ∑ i : Fin n, (y i.succ - sliceWitness b c i.succ) •
              exercise_3_29_ray i.succ = y := by
      ext j
      refine Fin.cases ?_ ?_ j
      · -- Successor rays vanish at the zeroth coordinate, so the head stays at `c`.
        calc
          (sliceWitness b c +
                ∑ i : Fin n, (y i.succ - sliceWitness b c i.succ) •
                  exercise_3_29_ray i.succ) 0
              = sliceWitness b c 0 +
                  (∑ i : Fin n, (y i.succ - sliceWitness b c i.succ) •
                    exercise_3_29_ray i.succ) 0 := by
                    simp [Pi.add_apply]
          _ = c := by
                rw [successorRaySum_apply_zero]
                simp [sliceWitness]
          _ = y 0 := by
                simp [y]
      · intro i
        -- At successor coordinates, the accumulated ray sum adds exactly the needed slack.
        rw [Pi.add_apply, successorRaySum_apply_succ]
        simp [y]
    simpa [hy_eq] using htranslate
  -- Add back the integer head part by iterating the head ray.
  have hx_region_translate :
      y + (m : ℝ) • exercise_3_29_ray (0 : Fin (n + 1)) ∈ region b := by
    exact
      add_nat_smul_mem_of_unitStep
        hy_region
        (fun {z} hz ↦ region_add_headRay_mem b hz)
        m
  have hx_eq_translate :
      y + (m : ℝ) • exercise_3_29_ray (0 : Fin (n + 1)) = x := by
    ext j
    refine Fin.cases ?_ ?_ j
    · -- The head translation restores `⌊x₀⌋ + fract(x₀)`.
      calc
        (y + (m : ℝ) • exercise_3_29_ray (0 : Fin (n + 1))) 0
            = y 0 + (m : ℝ) * 1 := by
                simp [Pi.add_apply, Pi.smul_apply, exercise_3_29_ray_apply]
        _ = c + (mZ : ℝ) := by simp [y, hm_cast]
        _ = x 0 := by rw [add_comm, hx0_eq]
    · intro i
      have hsucc_ne_zero : ¬ (i.succ : Fin (n + 1)) = 0 := by
        simp
      calc
        (y + (m : ℝ) • exercise_3_29_ray (0 : Fin (n + 1))) i.succ
            = y i.succ + (m : ℝ) * (-1 : ℝ) := by
                simp [Pi.add_apply, Pi.smul_apply, exercise_3_29_ray_apply, hsucc_ne_zero]
        _ = x i.succ + (mZ : ℝ) - (m : ℝ) := by
              simp [y]
              ring
        _ = x i.succ := by
              rw [hm_cast]
              ring
  simpa [hx_eq_translate] using hx_region_translate

/-- The full mixing hull
already satisfies every defining inequality in the mixing-inequalities region. -/
lemma mixingHull_subset_region
    (b : Fin n → ℚ) :
    mixingHull b ⊆ region b := by
  -- A convex set containing every generator automatically contains the whole convex hull.
  intro x hx
  have hxHull : x ∈ convexHull ℝ (mixingSet b) := by
    simpa [mixingHull] using hx
  exact convexHull_min (mixingSet_subset_region b)
    (convex_region b) hxHull

/-- The zero-level slice witness satisfies the type-one mixing inequality for an admissible list. -/
private lemma typeOne_on_sliceWitness_zero
    (b : Fin n → ℚ) (s : List (Fin n)) (hs : IsMixingIndexSequence b s) :
    typeOne b s (sliceWitness b 0) := by
  have hwitness :
      sliceWitness b 0 ∈ region b :=
    sliceWitness_mem_region b (show 0 ≤ (0 : ℝ) by simp)
      (show (0 : ℝ) < 1 by norm_num)
  exact (hwitness.2.2 s hs).1

/-- The slice witness at the first selected fractional part satisfies the type-two mixing inequality
for an admissible list. -/
private lemma typeTwo_on_firstSliceWitness
    (b : Fin n → ℚ) (first : Fin n) (tail : List (Fin n))
    (hs : IsMixingIndexSequence b (first :: tail)) :
    typeTwo b (first :: tail)
      (sliceWitness b (mixingFractionalPart b first)) := by
  have hfrac_nonneg : 0 ≤ mixingFractionalPart b first :=
    (by simpa [mixingFractionalPart_eq_fract] using Int.fract_nonneg ((b first : ℚ) : ℝ))
  have hfrac_lt_one : mixingFractionalPart b first < 1 := by
    rw [mixingFractionalPart_eq_fract]
    exact Int.fract_lt_one (((b first : ℚ) : ℝ))
  have hwitness :
      sliceWitness b (mixingFractionalPart b first) ∈ region b :=
    sliceWitness_mem_region b hfrac_nonneg hfrac_lt_one
  exact (hwitness.2.2 (first :: tail) hs).2

/-- The coefficient form of the type-one mixing inequality is valid on
`mixingHull b` because the hull lies in the shifted mixing region. -/
lemma typeOne_valid_on_mixingHull
    (b : Fin n → ℚ) (s : List (Fin n)) (hs : IsMixingIndexSequence b s) :
    is_valid_inequality
      (mixingHull b)
      (mixingInequalityTypeOneCoeff b s)
      (mixingInequalityTypeOneRhs b s) := by
  rw [is_valid_inequality_iff]
  intro x hx
  have hxRegion : x ∈ region b :=
    mixingHull_subset_region b hx
  exact (typeOneCoeff_iff b s hs x).2 ((hxRegion.2.2 s hs).1)

/-- The coefficient form of the type-two mixing inequality is valid on
`mixingHull b` by containment in the shifted mixing region. -/
lemma typeTwo_valid_on_mixingHull
    (b : Fin n → ℚ) (s : List (Fin n)) (hs : IsMixingIndexSequence b s) :
    is_valid_inequality
      (mixingHull b)
      (mixingInequalityTypeTwoCoeff b s)
      (mixingInequalityTypeTwoRhs b s) := by
  rw [is_valid_inequality_iff]
  intro x hx
  have hxRegion : x ∈ region b :=
    mixingHull_subset_region b hx
  exact (typeTwoCoeff_iff b s hs x).2 ((hxRegion.2.2 s hs).2)

end

end MixingInequality

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Siyuan Shao, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SupportFunction.Coordinate
public import ReasLib.Analysis.Convex.IntrinsicInterior
public import ReasLib.Analysis.Convex.HyperplaneSeparation
import ReasLib.Analysis.Convex.SupportingHyperplane
import ReasLib.Analysis.Convex.Separation
import ReasLib.Analysis.Normed.CoordinateDual
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Support inequalities for convex sets

In real coordinate space, the closure of a convex set is the intersection of all
its support halfspaces. Interior membership imposes strict support inequalities
in nonzero directions, while intrinsic interior membership requires strictness
in directions whose pairing varies on the set. Pointwise comparison of support
functions characterizes inclusion of closures.

The module also relates proper hyperplane separation to directional support
inequalities and gives real-valued versions of the characterizations for sets
with bounded directional pairings.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Sections 13 and 20.
-/

open scoped Topology

public section

namespace SupportFunction

variable {n : ℕ}

/-- For a convex set, its intrinsic interior has the same coordinate support. -/
theorem coordinate_intrinsicInterior (C : Set (Fin n → ℝ)) (hC : Convex ℝ C)
    (p : Fin n → ℝ) : coordinate (intrinsicInterior ℝ C) p = coordinate C p := by
  rw [← coordinate_closure (intrinsicInterior ℝ C) p, hC.closure_intrinsicInterior,
    coordinate_closure]

/-- A point belongs to the closure of a convex set exactly when all its pairings
are bounded above by the extended-real support in the corresponding directions. -/
theorem mem_closure_iff_coordinate (C : Set (Fin n → ℝ)) (x : Fin n → ℝ)
    (hC : Convex ℝ C) :
    x ∈ closure C ↔ ∀ p : Fin n → ℝ, ((dotProduct x p : ℝ) : EReal) ≤ coordinate C p := by
  constructor
  · intro hx p
    rw [← coordinate_closure C p]
    exact coe_dotProduct_le_coordinate hx
  · intro hall
    by_contra hx
    by_cases hne : C.Nonempty
    · obtain ⟨l, _, β, hxβ, hβ⟩ :=
        strict_separation_closed_convex_point hne.closure isClosed_closure hC.closure hx
      obtain ⟨p, hp⟩ := strongDual_eq_dotProduct_fin l
      have hbound : coordinate C p ≤ (β : EReal) :=
        (coordinate_le_coe_iff C p β).2 fun y hy => by
          simpa only [hp y, dotProduct_comm p y] using hβ y (subset_closure hy)
      have hxp := EReal.coe_le_coe_iff.1 ((hall p).trans hbound)
      exact hxβ.not_ge (by simpa only [hp x, dotProduct_comm p x] using hxp)
    · have hempty : C = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
      simpa [hempty, coordinate_apply] using hall 0

/-- At a member of a set, the pairing equals coordinate support precisely when it
maximizes the pairing on the set. -/
theorem isMaxOn_dotProduct_iff_eq_coordinate {C : Set (Fin n → ℝ)} (x p : Fin n → ℝ)
    (hx : x ∈ C) :
    IsMaxOn (fun y => dotProduct y p) C x ↔ ((dotProduct x p : ℝ) : EReal) = coordinate C p := by
  constructor
  · intro h
    exact le_antisymm (coe_dotProduct_le_coordinate hx) ((coordinate_le_coe_iff C p _).2 h)
  · intro h y hy
    exact EReal.coe_le_coe_iff.1 ((coe_dotProduct_le_coordinate hy).trans_eq h.symm)

/-- The intrinsic interior consists of members satisfying the support inequalities,
strictly in each direction whose pairing is nonconstant on the set. -/
theorem mem_intrinsicInterior_iff_coordinate (C : Set (Fin n → ℝ)) (x : Fin n → ℝ)
    (hC : Convex ℝ C) :
    x ∈ intrinsicInterior ℝ C ↔
      x ∈ C ∧ (∀ p : Fin n → ℝ, ((dotProduct x p : ℝ) : EReal) ≤ coordinate C p) ∧
        ∀ p : Fin n → ℝ,
          (∃ y ∈ C, ∃ z ∈ C, dotProduct y p ≠ dotProduct z p) →
          ((dotProduct x p : ℝ) : EReal) < coordinate C p := by
  constructor
  · intro hxri
    have hxC : x ∈ C := intrinsicInterior_subset hxri
    refine ⟨hxC, fun p => coe_dotProduct_le_coordinate hxC, ?_⟩
    intro p hnonconst
    apply lt_of_le_of_ne (coe_dotProduct_le_coordinate hxC)
    intro heq
    have hmax := (isMaxOn_dotProduct_iff_eq_coordinate x p hxC).2 heq
    obtain ⟨y, hy, z, hz, hyz⟩ := hnonconst
    have hsmall : ∃ w ∈ C, dotProduct w p < dotProduct x p := by
      by_contra h
      have hsame : ∀ w ∈ C, dotProduct w p = dotProduct x p := fun w hw =>
        le_antisymm (hmax hw) (le_of_not_gt (fun hlt => h ⟨w, hw, hlt⟩))
      exact hyz ((hsame y hy).trans (hsame z hz).symm)
    obtain ⟨w, hw, hlt⟩ := hsmall
    have hfront := (Convex.mem_intrinsicFrontier_iff_exists_isMaxOn n C hC x).2
      ⟨dotProductStrongDual p,
        ⟨w, hw, by simpa only [dotProductStrongDual_apply, dotProduct_comm p] using hlt⟩,
        (by
          intro y hy
          simpa only [dotProductStrongDual_apply, dotProduct_comm p] using hmax hy), hxC⟩
    have hdiff : x ∈ intrinsicClosure ℝ C \ intrinsicFrontier ℝ C := by
      rwa [intrinsicClosure_sdiff_intrinsicFrontier]
    exact hdiff.2 hfront.2
  · rintro ⟨hxC, _, hstrict⟩
    rw [← intrinsicClosure_sdiff_intrinsicFrontier]
    refine ⟨subset_intrinsicClosure hxC, ?_⟩
    intro hxfr
    obtain ⟨l, ⟨y, hy, hylt⟩, hmax, _⟩ :=
      (Convex.mem_intrinsicFrontier_iff_exists_isMaxOn n C hC x).1 ⟨hxC, hxfr⟩
    obtain ⟨p, hp⟩ := strongDual_eq_dotProduct_fin l
    have hp' (z : Fin n → ℝ) : l z = dotProduct z p := (hp z).trans (dotProduct_comm p z)
    have hlt : dotProduct y p < dotProduct x p := by simpa only [hp'] using hylt
    have heq := (isMaxOn_dotProduct_iff_eq_coordinate x p hxC).1 (by
      intro z hz
      simpa only [hp'] using hmax hz)
    exact (hstrict p ⟨y, hy, x, hxC, hlt.ne⟩).ne heq

/-- The interior of a convex set consists of its members with strictly smaller pairings
than its coordinate support in every nonzero direction. -/
theorem mem_interior_iff_coordinate (C : Set (Fin n → ℝ)) (x : Fin n → ℝ)
    (hC : Convex ℝ C) :
    x ∈ interior C ↔
      x ∈ C ∧ ∀ p : Fin n → ℝ, p ≠ 0 → ((dotProduct x p : ℝ) : EReal) < coordinate C p := by
  constructor
  · intro hxint
    refine ⟨interior_subset hxint, ?_⟩
    intro xStar hxStar0
    have hxnhds : C ∈ nhds x := (mem_interior_iff_mem_nhds).1 hxint
    rcases Metric.mem_nhds_iff.1 hxnhds with ⟨ε, hεpos, hball⟩
    have hnormpos : 0 < ‖xStar‖ := norm_pos_iff.2 hxStar0
    let t : Real := ε / (2 * ‖xStar‖)
    have htpos : 0 < t := by
      have hden : 0 < 2 * ‖xStar‖ := mul_pos (by norm_num) hnormpos
      exact div_pos hεpos hden
    have htlt : ‖t • xStar‖ < ε := by
      have : ‖t • xStar‖ = t * ‖xStar‖ := by
        simp [norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
      -- `t * ‖xStar‖ = ε / 2`.
      have htcalc : t * ‖xStar‖ = ε / 2 := by
        have hxnorm : (‖xStar‖ : ℝ) ≠ 0 := ne_of_gt hnormpos
        have : (ε / (2 * ‖xStar‖)) * ‖xStar‖ = ε / 2 := by
          field_simp [hxnorm]
        simpa [t] using this
      -- `ε / 2 < ε` since `ε > 0`.
      have hhalf : ε / 2 < ε := by nlinarith
      simpa [this, htcalc] using hhalf
    have hyball : x + t • xStar ∈ Metric.ball x ε := by
      simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using htlt
    have hyC : x + t • xStar ∈ C := hball hyball
    have hxStarpos : 0 < dotProduct xStar xStar := by
      have h := (Matrix.dotProduct_self_star_pos_iff (v := xStar)).2 hxStar0
      simpa using h
    have hinc : dotProduct x xStar < dotProduct (x + t • xStar) xStar := by
      have : dotProduct (x + t • xStar) xStar = dotProduct x xStar + t * dotProduct xStar xStar := by
        -- Use commutativity to expand along the right argument.
        calc
          dotProduct (x + t • xStar) xStar
              = dotProduct xStar (x + t • xStar) := by simp [dotProduct_comm]
          _ = dotProduct xStar x + dotProduct xStar (t • xStar) := by
                simp [dotProduct_add]
          _ = dotProduct x xStar + t * dotProduct xStar xStar := by
                simp [dotProduct_comm, dotProduct_smul, smul_eq_mul]
      have hpos : 0 < t * dotProduct xStar xStar := mul_pos htpos hxStarpos
      simpa [this] using (lt_add_of_pos_right (dotProduct x xStar) hpos)
    exact (EReal.coe_lt_coe_iff.2 hinc).trans_le (coe_dotProduct_le_coordinate hyC)
  · rintro ⟨hxC, hs⟩
    by_contra hx
    obtain ⟨p, hp, hmax⟩ :=
      Convex.exists_dotProduct_normal_of_mem_frontier n C hC x hxC ⟨subset_closure hxC, hx⟩
    exact (hs p hp).ne ((isMaxOn_dotProduct_iff_eq_coordinate x p hxC).1 hmax)

/-- The intersection of all the support halfspaces of a convex set is its closure. -/
theorem setOf_coordinate_le_eq_closure (C : Set (Fin n → ℝ)) (hC : Convex ℝ C) :
    {x : Fin n → ℝ | ∀ p : Fin n → ℝ, ((dotProduct x p : ℝ) : EReal) ≤ coordinate C p} =
      closure C := by
  ext x
  exact (mem_closure_iff_coordinate C x hC).symm

/-- Closure inclusion of convex sets is equivalent to pointwise comparison of their
extended-real coordinate support functions. -/
theorem closure_subset_iff_coordinate_le (C D : Set (Fin n → ℝ))
    (hC : Convex ℝ C) (hD : Convex ℝ D) :
    closure C ⊆ closure D ↔ coordinate C ≤ coordinate D := by
  constructor
  · intro h p
    rw [← coordinate_closure C p, ← coordinate_closure D p]
    exact coordinate_mono h p
  · intro h x hx
    exact (mem_closure_iff_coordinate D x hD).2 fun p =>
      ((mem_closure_iff_coordinate C x hC).1 hx p).trans (h p)

/-- A nonempty convex set with infinite coordinate support in every nonzero
direction is the whole coordinate space. -/
theorem eq_univ_of_coordinate_eq_top (C : Set (Fin n → ℝ)) (hconv : Convex ℝ C)
    (hne : C.Nonempty) (htop : ∀ p : Fin n → ℝ, p ≠ 0 → coordinate C p = ⊤) :
    C = Set.univ := by
  by_cases hn : 0 < n
  · by_contra hne_univ
    obtain ⟨p, β, hp, hC⟩ :=
      exists_closedHalfspace_superset_of_convex_ne_univ n C hn hconv hne_univ
    have hle := (coordinate_le_coe_iff C p β).2 fun x hx => hC hx
    rw [htop p hp] at hle
    exact (not_top_le_coe β) hle
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    obtain ⟨x, hx⟩ := hne
    ext y
    simpa only [Subsingleton.elim y x, Set.mem_univ, iff_true] using hx

/-- The origin is in the interior of a nonempty convex set if and only if the
coordinate support is strictly positive in every nonzero direction. -/
theorem zero_mem_interior_iff_coordinate_pos (C : Set (Fin n → ℝ))
    (hconv : Convex ℝ C) (hne : C.Nonempty) :
    (0 : Fin n → ℝ) ∈ interior C ↔ ∀ p : Fin n → ℝ, p ≠ 0 → (0 : EReal) < coordinate C p := by
  have hiff := mem_interior_iff_coordinate C 0 hconv
  constructor
  · intro h
    simpa only [zero_dotProduct, EReal.coe_zero] using (hiff.1 h).2
  · intro hpos
    have hzero : (0 : Fin n → ℝ) ∈ C := by
      by_contra hout
      obtain ⟨H, hH⟩ := cor11_5_2_exists_hyperplaneSeparatesProperly_point hne hconv hout
      obtain ⟨p, β, hp, _, hβ, hC, _⟩ :=
        hyperplaneSeparatesProperly_oriented n H {0} C hH
      have hβ0 : β ≤ 0 := by
        simpa only [zero_dotProduct] using hβ 0 (Set.mem_singleton 0)
      have hle := (coordinate_le_coe_iff C p β).2 hC
      exact (not_lt_of_ge (hle.trans (by exact_mod_cast hβ0))) (hpos p hp)
    exact hiff.2 ⟨hzero, by simpa only [zero_dotProduct, EReal.coe_zero] using hpos⟩

/-- A proper separating hyperplane that misses a point of the right set yields a
direction in which the left support is bounded by the negated opposite right support
and differs from the right support in the given direction. -/
lemma exists_coordinate_counterexample_of_properSeparation
    {n : ℕ} {C₁ C₂ : Set (Fin n → ℝ)}
    (hSep :
      ∃ H : Set (Fin n → ℝ), HyperplaneSeparatesProperly n H C₁ C₂ ∧ ¬ C₂ ⊆ H) :
    ∃ xStar : Fin n → ℝ,
      coordinate C₁ xStar ≤ -coordinate C₂ (-xStar) ∧
        coordinate C₁ xStar ≠ coordinate C₂ xStar := by
  rcases hSep with ⟨H, hHsep, hC₂notSubset⟩
  rcases hyperplaneSeparatesProperly_oriented n H C₁ C₂ hHsep with
    ⟨b, β, hb0, hHdef, hC₁_ge, hC₂_le, hnotBoth⟩
  let xStar : Fin n → ℝ := -b
  have hC₁xStarLeNegBeta : ∀ x : Fin n → ℝ, x ∈ C₁ → dotProduct x xStar ≤ -β := by
    intro x hxC₁
    have hxGe : β ≤ dotProduct x b := hC₁_ge x hxC₁
    have hxLe : -(dotProduct x b) ≤ -β := neg_le_neg hxGe
    simpa [xStar, dotProduct_neg] using hxLe
  have hSupportC₁xStarLeNegBeta : coordinate C₁ xStar ≤ ((-β : ℝ) : EReal) :=
    (coordinate_le_coe_iff C₁ xStar (-β)).2 hC₁xStarLeNegBeta
  have hSupportC₂bLeBeta : coordinate C₂ b ≤ (β : EReal) :=
    (coordinate_le_coe_iff C₂ b β).2 hC₂_le
  have hNegBetaLeNegSupportC₂b : ((-β : ℝ) : EReal) ≤ -coordinate C₂ b := by
    exact (EReal.neg_le_neg_iff).2 hSupportC₂bLeBeta
  have hPremise :
      coordinate C₁ xStar ≤ -coordinate C₂ (-xStar) := by
    have hStep1 : coordinate C₁ xStar ≤ ((-β : ℝ) : EReal) := hSupportC₁xStarLeNegBeta
    have hStep2 : ((-β : ℝ) : EReal) ≤ -coordinate C₂ (-xStar) := by
      simpa [xStar] using hNegBetaLeNegSupportC₂b
    exact le_trans hStep1 hStep2
  have hWitnessStrict :
      ∃ y : Fin n → ℝ, y ∈ C₂ ∧ (-β : ℝ) < dotProduct y xStar := by
    rcases Set.not_subset.1 hC₂notSubset with ⟨y, hyC₂, hyNotH⟩
    have hyNe : dotProduct y b ≠ β := by
      intro hyEq
      apply hyNotH
      simpa [hHdef, hyEq]
    have hyLe : dotProduct y b ≤ β := hC₂_le y hyC₂
    have hyLt : dotProduct y b < β := lt_of_le_of_ne hyLe hyNe
    have hyGt : (-β : ℝ) < dotProduct y xStar := by
      have hNegLt : (-β : ℝ) < -(dotProduct y b) := neg_lt_neg hyLt
      simpa [xStar, dotProduct_neg] using hNegLt
    exact ⟨y, hyC₂, hyGt⟩
  have hNegBetaLtSupportC₂xStar : ((-β : ℝ) : EReal) < coordinate C₂ xStar := by
    rcases hWitnessStrict with ⟨y, hyC₂, hyGt⟩
    have hyLeSup : ((dotProduct y xStar : ℝ) : EReal) ≤ coordinate C₂ xStar :=
      coe_dotProduct_le_coordinate hyC₂
    have hyGtEReal : ((-β : ℝ) : EReal) < ((dotProduct y xStar : ℝ) : EReal) :=
      (EReal.coe_lt_coe_iff).2 hyGt
    exact lt_of_lt_of_le hyGtEReal hyLeSup
  have hStrict : coordinate C₁ xStar < coordinate C₂ xStar := by
    exact lt_of_le_of_lt hSupportC₁xStarLeNegBeta hNegBetaLtSupportC₂xStar
  have hNotEq : coordinate C₁ xStar ≠ coordinate C₂ xStar := ne_of_lt hStrict
  exact ⟨xStar, hPremise, hNotEq⟩

/-- For two nonempty sets, a direction in which the left support is bounded by the
negated opposite right support and differs from the right support yields a proper
separating hyperplane that misses a point of the right set. -/
lemma exists_properSeparation_of_coordinate_counterexample
    {n : ℕ} {C₁ C₂ : Set (Fin n → ℝ)}
    (hC₁ne : C₁.Nonempty) (hC₂ne : C₂.Nonempty)
    (hCounter :
      ∃ xStar : Fin n → ℝ,
        coordinate C₁ xStar ≤ -coordinate C₂ (-xStar) ∧
          coordinate C₁ xStar ≠ coordinate C₂ xStar) :
    ∃ H : Set (Fin n → ℝ), HyperplaneSeparatesProperly n H C₁ C₂ ∧ ¬ C₂ ⊆ H := by
  rcases hCounter with ⟨xStar, hLe, hNe⟩
  have hSupportC₁xStarNeTop : coordinate C₁ xStar ≠ ⊤ := by
    intro hTop
    have hTopLe : (⊤ : EReal) ≤ -coordinate C₂ (-xStar) := by
      simpa [hTop] using hLe
    have hTopEq : -coordinate C₂ (-xStar) = (⊤ : EReal) := (top_le_iff.mp hTopLe)
    have hBotEq : coordinate C₂ (-xStar) = (⊥ : EReal) := by
      have hNegEq : -(-coordinate C₂ (-xStar)) = -((⊤ : EReal)) :=
        congrArg Neg.neg hTopEq
      simpa using hNegEq
    exact coordinate_ne_bot_of_nonempty hC₂ne (-xStar) hBotEq
  let β : ℝ := (coordinate C₁ xStar).toReal
  have hSupportC₁xStarEqBeta : coordinate C₁ xStar = (β : EReal) :=
    (coordinate_coe_toReal hC₁ne hSupportC₁xStarNeTop).symm
  have hC₁leBeta : ∀ x : Fin n → ℝ, x ∈ C₁ → dotProduct x xStar ≤ β :=
    (coordinate_le_coe_iff C₁ xStar β).1 hSupportC₁xStarEqBeta.le
  have hBetaLeNegSupportC₂NegXStar : (β : EReal) ≤ -coordinate C₂ (-xStar) := by
    simpa [hSupportC₁xStarEqBeta] using hLe
  have hSupportC₂NegXStarLeNegBeta : coordinate C₂ (-xStar) ≤ ((-β : ℝ) : EReal) := by
    have hNeg : coordinate C₂ (-xStar) ≤ -(β : EReal) :=
      (EReal.le_neg).1 hBetaLeNegSupportC₂NegXStar
    simpa using hNeg
  have hC₂negBound : ∀ y : Fin n → ℝ, y ∈ C₂ → dotProduct y (-xStar) ≤ -β :=
    (coordinate_le_coe_iff C₂ (-xStar) (-β)).1 hSupportC₂NegXStarLeNegBeta
  have hC₂geBeta : ∀ y : Fin n → ℝ, y ∈ C₂ → β ≤ dotProduct y xStar := by
    intro y hyC₂
    have hyNegLe : dotProduct y (-xStar) ≤ -β := hC₂negBound y hyC₂
    have hyNegLe' : -(dotProduct y xStar) ≤ -β := by
      simpa [dotProduct_neg] using hyNegLe
    exact (neg_le_neg_iff).1 hyNegLe'
  have hxStarNeZero : xStar ≠ 0 := by
    intro hxStarZero
    apply hNe
    rw [hxStarZero, coordinate_zero_of_nonempty hC₁ne, coordinate_zero_of_nonempty hC₂ne]
  let H : Set (Fin n → ℝ) := {x : Fin n → ℝ | dotProduct x xStar = β}
  have hC₁subsetLeHalf : C₁ ⊆ {x : Fin n → ℝ | dotProduct x xStar ≤ β} := by
    intro x hxC₁
    exact hC₁leBeta x hxC₁
  have hC₂subsetGeHalf : C₂ ⊆ {x : Fin n → ℝ | β ≤ dotProduct x xStar} := by
    intro y hyC₂
    exact hC₂geBeta y hyC₂
  have hSep : HyperplaneSeparates n H C₁ C₂ := by
    refine ⟨hC₁ne, hC₂ne, xStar, β, hxStarNeZero, ?_, ?_⟩
    · ext x
      simp [H]
    · exact Or.inl ⟨hC₁subsetLeHalf, hC₂subsetGeHalf⟩
  have hC₂notSubsetH : ¬ C₂ ⊆ H := by
    intro hC₂subsetH
    have hSupportC₂xStarEqBeta : coordinate C₂ xStar = (β : EReal) :=
      coordinate_eq_of_subset_level hC₂ne hC₂subsetH
    have hEq : coordinate C₁ xStar = coordinate C₂ xStar := by
      calc
        coordinate C₁ xStar = (β : EReal) := hSupportC₁xStarEqBeta
        _ = coordinate C₂ xStar := hSupportC₂xStarEqBeta.symm
    exact hNe hEq
  have hProper : HyperplaneSeparatesProperly n H C₁ C₂ := by
    refine ⟨hSep, ?_⟩
    intro hBoth
    exact hC₂notSubsetH hBoth.2
  exact ⟨H, hProper, hC₂notSubsetH⟩

end SupportFunction

/-- A convex set, its closure and its intrinsic interior have the same real support. -/
theorem supportFunction_eq_closure_and_intrinsicInterior {n : Nat} (C : Set (Fin n → Real))
    (hC : Convex ℝ C) :
    ∀ xStar : Fin n → Real,
      supportFunction C xStar = supportFunction (closure C) xStar ∧
        supportFunction (closure C) xStar = supportFunction (intrinsicInterior ℝ C) xStar := by
  intro p
  exact ⟨supportFunction_eq_closure C p, by
    rw [supportFunction_eq_closure (intrinsicInterior ℝ C) p, hC.closure_intrinsicInterior]⟩

/-- If `-supportFunction (-xStar) ≠ supportFunction xStar`, then a maximizer of `dotProduct · xStar` is not a minimizer. -/
private lemma exists_lt_dotProduct_of_ne_neg_supportFunction {n : Nat} {C : Set (Fin n → Real)}
    (x xStar : Fin n → Real) (hxC : x ∈ C)
    (hxEq : dotProduct x xStar = supportFunction C xStar)
    (hne : -(supportFunction C (-xStar)) ≠ supportFunction C xStar)
    (hbdd : BddAbove (Set.image (fun y : Fin n → Real => dotProduct y xStar) C)) :
    ∃ y, y ∈ C ∧ dotProduct y xStar < dotProduct x xStar := by
  classical
  by_contra h
  have hnot : ∀ y, y ∈ C → ¬ dotProduct y xStar < dotProduct x xStar := by
    intro y hyC hylt
    exact h ⟨y, hyC, hylt⟩
  have hle : ∀ y, y ∈ C → dotProduct y xStar ≤ dotProduct x xStar := by
    intro y hyC
    have hyLe : dotProduct y xStar ≤ supportFunction C xStar :=
      dotProduct_le_supportFunction (C := C) (xStar := xStar) (y := y) hbdd hyC
    simpa [hxEq] using hyLe
  have heq : ∀ y, y ∈ C → dotProduct y xStar = dotProduct x xStar := by
    intro y hyC
    exact (le_antisymm (hle y hyC) (le_of_not_gt (hnot y hyC)))
  let S : Set ℝ := Set.image (fun y : Fin n → Real => dotProduct y xStar) C
  have hxS : dotProduct x xStar ∈ S := ⟨x, hxC, rfl⟩
  have hlb : ∀ r ∈ S, dotProduct x xStar ≤ r := by
    rintro r ⟨y, hyC, rfl⟩
    simp [heq y hyC]
  have hbddBelow : BddBelow S := ⟨dotProduct x xStar, hlb⟩
  have hsInf : sInf S = dotProduct x xStar := by
    refine le_antisymm (csInf_le hbddBelow hxS) ?_
    exact le_csInf ⟨dotProduct x xStar, hxS⟩ hlb
  have : -(supportFunction C (-xStar)) = dotProduct x xStar := by
    simpa [S] using (sInf_dotProduct_eq_neg_supportFunction C xStar).symm.trans hsInf
  exact hne (this.trans hxEq)

/-- A convex set with bounded dot products in every direction has closure described by
the inequalities against its real support, provided the set is nonempty. -/
theorem mem_closure_iff_forall_dotProduct_le_supportFunction {n : Nat} (C : Set (Fin n → Real))
    (x : Fin n → Real) (hC : Convex ℝ C) (hCne : C.Nonempty)
    (hCbd : ∀ xStar : Fin n → Real,
      BddAbove (Set.image (fun y : Fin n → Real => dotProduct y xStar) C)) :
    x ∈ closure C ↔ ∀ xStar : Fin n → Real, dotProduct x xStar ≤ supportFunction C xStar := by
  rw [SupportFunction.mem_closure_iff_coordinate C x hC]
  constructor
  · intro hall p
    exact EReal.coe_le_coe_iff.1 (by
      simpa only [SupportFunction.coordinate_eq_coe_supportFunction C p hCne (hCbd p)] using hall p)
  · intro hall p
    rw [SupportFunction.coordinate_eq_coe_supportFunction C p hCne (hCbd p)]
    exact EReal.coe_le_coe_iff.2 (hall p)

private lemma nonconstant_iff_neg_coordinate_ne {n : ℕ}
    (C : Set (Fin n → ℝ)) (p : Fin n → ℝ) (hne : C.Nonempty) :
    (∃ y ∈ C, ∃ z ∈ C, dotProduct y p ≠ dotProduct z p) ↔
      -SupportFunction.coordinate C (-p) ≠ SupportFunction.coordinate C p := by
  rw [← SupportFunction.sInf_dotProduct_eq_neg_coordinate, SupportFunction.coordinate_apply]
  let f : (Fin n → ℝ) → EReal := fun x => ((dotProduct x p : ℝ) : EReal)
  change (∃ y ∈ C, ∃ z ∈ C, dotProduct y p ≠ dotProduct z p) ↔ sInf (f '' C) ≠ sSup (f '' C)
  constructor
  · rintro ⟨y, hy, z, hz, hyz⟩ h
    have hval (x : Fin n → ℝ) (hx : x ∈ C) : f x = sSup (f '' C) := by
      have hmem : f x ∈ f '' C := ⟨x, hx, rfl⟩
      have hl := sInf_le hmem
      rw [h] at hl
      exact le_antisymm (le_sSup hmem) hl
    exact hyz (EReal.coe_eq_coe_iff.1 ((hval y hy).trans (hval z hz).symm))
  · intro h
    by_contra hn
    obtain ⟨x, hx⟩ := hne
    have hf (y : Fin n → ℝ) (hy : y ∈ C) : f y = f x := by
      have heq : dotProduct y p = dotProduct x p :=
        Classical.byContradiction fun hne => hn ⟨y, hy, x, hx, hne⟩
      exact congrArg (fun r : ℝ => (r : EReal)) heq
    have himage : f '' C = {f x} := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact Set.mem_singleton_iff.2 (hf z hz)
      · intro hy
        exact ⟨x, hx, (Set.mem_singleton_iff.1 hy).symm⟩
    exact h (by simp [himage])

/-- The origin belongs to the intrinsic interior of a nonempty convex set exactly when
coordinate support is positive in every direction outside the symmetric zero case. -/
theorem SupportFunction.zero_mem_intrinsicInterior_iff_coordinate_pos {n : Nat}
    (C : Set (Fin n → Real)) (hCconv : Convex ℝ C) (hCne : C.Nonempty) :
    (0 : Fin n → Real) ∈ intrinsicInterior ℝ C ↔
      ∀ y : Fin n → Real,
        (¬ (-(SupportFunction.coordinate C (-y)) = SupportFunction.coordinate C y ∧ SupportFunction.coordinate C y = 0)) →
          SupportFunction.coordinate C y > (0 : EReal) := by
  constructor
  · intro hri y h
    have h0 := intrinsicInterior_subset hri
    have hnonneg (p : Fin n → ℝ) : 0 ≤ coordinate C p := by
      simpa only [zero_dotProduct, EReal.coe_zero] using coe_dotProduct_le_coordinate (p := p) h0
    have hne : -coordinate C (-y) ≠ coordinate C y := by
      intro heq
      have hle : coordinate C y ≤ 0 := by
        rw [← heq]
        simpa only [neg_zero] using EReal.neg_le_neg_iff.mpr (hnonneg (-y))
      exact h ⟨heq, le_antisymm hle (hnonneg y)⟩
    have hstrict := (mem_intrinsicInterior_iff_coordinate C 0 hCconv).1 hri
    simpa only [zero_dotProduct, EReal.coe_zero] using
      hstrict.2.2 y ((nonconstant_iff_neg_coordinate_ne C y hCne).2 hne)
  · intro hpos
    have hnonneg (y : Fin n → ℝ) : 0 ≤ coordinate C y := by
      by_cases h : -coordinate C (-y) = coordinate C y ∧ coordinate C y = 0
      · rw [h.2]
      · exact (hpos y h).le
    have hweak : ∀ y : Fin n → ℝ, ((dotProduct (0 : Fin n → ℝ) y : ℝ) : EReal) ≤
        coordinate C y := by
      simpa only [zero_dotProduct, EReal.coe_zero] using hnonneg
    have h0 := (mem_closure_iff_coordinate C 0 hCconv).2 hweak
    rw [← hCconv.intrinsicInterior_closure]
    refine (mem_intrinsicInterior_iff_coordinate (closure C) 0 hCconv.closure).2
      ⟨h0, by simpa only [coordinate_closure] using hweak, ?_⟩
    intro y hnonconst
    have hne := (nonconstant_iff_neg_coordinate_ne (closure C) y hCne.closure).1 hnonconst
    rw [coordinate_closure, coordinate_closure] at hne
    simpa only [zero_dotProduct, EReal.coe_zero, coordinate_closure] using
      hpos y (fun h => hne h.1)

/-- The intrinsic interior of a nonempty convex set with directionally bounded dot products
consists of the members satisfying all real support bounds, strictly where support
differs from the infimum in the same direction. -/
theorem mem_intrinsicInterior_iff_supportFunction {n : Nat}
    (C : Set (Fin n → Real)) (x : Fin n → Real) (hC : Convex ℝ C) (hCne : C.Nonempty)
    (hCbd : ∀ xStar : Fin n → Real,
      BddAbove (Set.image (fun y : Fin n → Real => dotProduct y xStar) C)) :
    x ∈ intrinsicInterior ℝ C ↔
      x ∈ C ∧
        (∀ xStar : Fin n → Real, dotProduct x xStar ≤ supportFunction C xStar) ∧
          ∀ xStar : Fin n → Real,
            (-(supportFunction C (-xStar)) ≠ supportFunction C xStar) →
              dotProduct x xStar < supportFunction C xStar := by
  classical
  constructor
  · intro hxri
    have hxC : x ∈ C := intrinsicInterior_subset (𝕜 := ℝ) (s := C) hxri
    refine ⟨hxC, ?_, ?_⟩
    · intro xStar
      exact dotProduct_le_supportFunction (C := C) (xStar := xStar) (y := x) (hCbd xStar)
        hxC
    · intro xStar hne
      have hxle : dotProduct x xStar ≤ supportFunction C xStar :=
        dotProduct_le_supportFunction (C := C) (xStar := xStar) (y := x) (hCbd xStar) hxC
      by_contra hnot
      have hxEq : dotProduct x xStar = supportFunction C xStar := by
        by_contra hne'
        exact hnot (lt_of_le_of_ne hxle hne')
      rcases
          exists_lt_dotProduct_of_ne_neg_supportFunction (C := C) x xStar hxC hxEq hne
            (hCbd xStar) with
        ⟨y0, hy0C, hy0lt⟩
      have hxmax : IsMaxOn (fun y : Fin n → Real => dotProduct y xStar) C x := by
        intro y hyC
        have hyLe : dotProduct y xStar ≤ supportFunction C xStar :=
          dotProduct_le_supportFunction (C := C) (xStar := xStar) (y := y) (hCbd xStar) hyC
        simpa [hxEq] using hyLe
      have hxfr' : x ∈ C ∧ x ∈ intrinsicFrontier ℝ C := by
        refine
          (Convex.mem_intrinsicFrontier_iff_exists_isMaxOn (n := n) (C := C) hC x).2 ?_
        refine ⟨dotProductStrongDual xStar, ?_, ?_, hxC⟩
        · refine ⟨y0, hy0C, ?_⟩
          simpa only [dotProductStrongDual_apply, dotProduct_comm xStar] using hy0lt
        · intro y hyC
          simpa only [dotProductStrongDual_apply, dotProduct_comm xStar] using (hxmax (a := y) hyC)
      have hxnotfr : x ∉ intrinsicFrontier ℝ C := by
        intro hxfr
        rcases (mem_intrinsicInterior (𝕜 := ℝ) (s := C) (x := x)).1 hxri with ⟨y, hyint, hyEq⟩
        rcases (mem_intrinsicFrontier (𝕜 := ℝ) (s := C) (x := x)).1 hxfr with ⟨z, hzfr, hzEq⟩
        have hyz : y = z := by
          apply Subtype.ext
          exact hyEq.trans hzEq.symm
        exact hzfr.2 (by simpa [hyz] using hyint)
      exact hxnotfr hxfr'.2
  · rintro ⟨hxC, _, hstrict⟩
    have hxnotfr : x ∉ intrinsicFrontier ℝ C := by
      intro hxfr
      have hxCF : x ∈ C ∧ x ∈ intrinsicFrontier ℝ C := ⟨hxC, hxfr⟩
      rcases
          (Convex.mem_intrinsicFrontier_iff_exists_isMaxOn (n := n) (C := C) hC x).1 hxCF with
        ⟨l, ⟨y0, hy0C, hy0lt⟩, hxmax, _hxC⟩
      obtain ⟨xStar, hl⟩ := strongDual_eq_dotProduct_fin l
      have hl_apply (y : Fin n → ℝ) : l y = dotProduct y xStar :=
        (hl y).trans (dotProduct_comm xStar y)
      have hxmax' : IsMaxOn (fun y : Fin n → Real => dotProduct y xStar) C x := by
        intro y hyC
        have : l y ≤ l x := hxmax (a := y) hyC
        simpa [hl_apply y, hl_apply x] using this
      have hxEq :
          dotProduct x xStar = supportFunction C xStar :=
        (isMaxOn_dotProduct_iff_eq_supportFunction (C := C) xStar x hxC (hCbd xStar)).1
          hxmax'
      have hy0lt' : dotProduct y0 xStar < dotProduct x xStar := by
        simpa [hl_apply y0, hl_apply x] using hy0lt
      have hneE := (nonconstant_iff_neg_coordinate_ne C xStar hCne).1
        ⟨y0, hy0C, x, hxC, hy0lt'.ne⟩
      have hne : -(supportFunction C (-xStar)) ≠ supportFunction C xStar := by
        intro h
        apply hneE
        rw [SupportFunction.coordinate_eq_coe_supportFunction C (-xStar) hCne (hCbd (-xStar)),
          SupportFunction.coordinate_eq_coe_supportFunction C xStar hCne (hCbd xStar)]
        rw [← EReal.coe_neg]
        exact EReal.coe_eq_coe_iff.2 h
      have hlt : dotProduct x xStar < supportFunction C xStar := hstrict xStar hne
      rw [hxEq] at hlt
      exact (lt_irrefl (supportFunction C xStar)) hlt
    have hxcl : x ∈ intrinsicClosure ℝ C := subset_intrinsicClosure (𝕜 := ℝ) (s := C) hxC
    have hxmem : x ∈ intrinsicClosure ℝ C \ intrinsicFrontier ℝ C := ⟨hxcl, hxnotfr⟩
    -- Rewrite the goal using `intrinsicClosure \ intrinsicFrontier = intrinsicInterior`.
    rw [← intrinsicClosure_sdiff_intrinsicFrontier (𝕜 := ℝ) (s := C)]
    exact hxmem

/-- For a convex set with bounded dot products in every direction, interior points
are precisely the members satisfying strict real support inequalities in nonzero directions. -/
theorem mem_interior_iff_forall_dotProduct_lt_supportFunction {n : Nat} (C : Set (Fin n → Real))
    (x : Fin n → Real) (hC : Convex ℝ C)
    (hCbd : ∀ xStar : Fin n → Real,
      BddAbove (Set.image (fun y : Fin n → Real => dotProduct y xStar) C)) :
    x ∈ interior C ↔
      x ∈ C ∧ ∀ xStar : Fin n → Real, xStar ≠ 0 → dotProduct x xStar < supportFunction C xStar := by
  rw [SupportFunction.mem_interior_iff_coordinate C x hC]
  constructor
  · rintro ⟨hx, hp⟩
    refine ⟨hx, fun p hp0 => EReal.coe_lt_coe_iff.1 ?_⟩
    simpa only [SupportFunction.coordinate_eq_coe_supportFunction C p ⟨x, hx⟩ (hCbd p)]
      using hp p hp0
  · rintro ⟨hx, hp⟩
    refine ⟨hx, fun p hp0 => ?_⟩
    rw [SupportFunction.coordinate_eq_coe_supportFunction C p ⟨x, hx⟩ (hCbd p)]
    exact EReal.coe_lt_coe_iff.2 (hp p hp0)

/-- For nonempty convex sets with directionally bounded dot products, closure inclusion
is equivalent to pointwise comparison of real support functions. -/
theorem closure_subset_iff_supportFunction_le {n : Nat} (C₁ C₂ : Set (Fin n → Real))
    (hC₁ : Convex ℝ C₁) (hC₂ : Convex ℝ C₂) (hC₁ne : C₁.Nonempty) (hC₂ne : C₂.Nonempty)
    (hC₁bd : ∀ xStar : Fin n → Real,
      BddAbove (Set.image (fun y : Fin n → Real => dotProduct y xStar) C₁))
    (hC₂bd : ∀ xStar : Fin n → Real,
      BddAbove (Set.image (fun y : Fin n → Real => dotProduct y xStar) C₂)) :
    closure C₁ ⊆ closure C₂ ↔ supportFunction C₁ ≤ supportFunction C₂ := by
  constructor
  · intro hsub xStar
    have hsub' : C₁ ⊆ closure C₂ := by
      intro x hx
      exact hsub (subset_closure hx)
    have hbd' :
        BddAbove (Set.image (fun x : Fin n → Real => dotProduct x xStar) (closure C₂)) :=
      bddAbove_dotProduct_image_closure (C := C₂) (xStar := xStar) (hC₂bd xStar)
    have hle : supportFunction C₁ xStar ≤ supportFunction (closure C₂) xStar :=
      supportFunction_mono_of_bddAbove (C₁ := C₁) (C₂ := closure C₂) xStar hsub' hC₁ne hbd'
    rw [supportFunction_eq_closure C₂ xStar]
    exact hle
  · intro hle x hxcl
    have hxle : ∀ xStar : Fin n → Real, dotProduct x xStar ≤ supportFunction C₁ xStar :=
      (mem_closure_iff_forall_dotProduct_le_supportFunction (C := C₁) (x := x) hC₁ hC₁ne hC₁bd).1 hxcl
    have hxle' : ∀ xStar : Fin n → Real, dotProduct x xStar ≤ supportFunction C₂ xStar := by
      intro xStar
      exact le_trans (hxle xStar) (hle xStar)
    exact
      (mem_closure_iff_forall_dotProduct_le_supportFunction (C := C₂) (x := x) hC₂ hC₂ne hC₂bd).2 hxle'

/-- For a convex set `C` with well-defined support function, the set of points satisfying all
supporting inequalities is the closure of `C`. -/
lemma setOf_supportFunction_le_eq_closure {n : Nat} (C : Set (Fin n → Real))
    (hC : Convex ℝ C) (hCne : C.Nonempty)
    (hCbd : ∀ xStar : Fin n → Real,
      BddAbove (Set.image (fun y : Fin n → Real => dotProduct y xStar) C)) :
    {x : Fin n → Real | ∀ xStar : Fin n → Real, dotProduct x xStar ≤ supportFunction C xStar} =
      closure C := by
  ext x
  simpa using
    (mem_closure_iff_forall_dotProduct_le_supportFunction (C := C) (x := x) hC hCne hCbd).symm

/-- A nonempty closed convex set with directionally bounded dot products is recovered
as the intersection of the halfspaces given by its real support. -/
theorem setOf_supportFunction_le_eq_of_isClosed {n : Nat} (C : Set (Fin n → Real))
    (hC : Convex ℝ C) (hCclosed : IsClosed C) (hCne : C.Nonempty)
    (hCbd : ∀ xStar : Fin n → Real,
      BddAbove (Set.image (fun y : Fin n → Real => dotProduct y xStar) C)) :
    {x : Fin n → Real | ∀ xStar : Fin n → Real, dotProduct x xStar ≤ supportFunction C xStar} = C := by
  calc
    {x : Fin n → Real | ∀ xStar : Fin n → Real, dotProduct x xStar ≤ supportFunction C xStar} =
        closure C := by
          simpa using
            (setOf_supportFunction_le_eq_closure (C := C) hC hCne hCbd)
    _ = C := hCclosed.closure_eq

/-- Nonempty closed convex sets with directionally bounded dot products coincide
when their real support functions coincide. -/
theorem eq_of_supportFunction_eq_of_closed_convex {n : Nat} {C₁ C₂ : Set (Fin n → Real)}
    (hC₁ : Convex ℝ C₁) (hC₂ : Convex ℝ C₂) (hC₁closed : IsClosed C₁) (hC₂closed : IsClosed C₂)
    (hC₁ne : C₁.Nonempty) (hC₂ne : C₂.Nonempty)
    (hC₁bd : ∀ xStar : Fin n → Real,
      BddAbove (Set.image (fun y : Fin n → Real => dotProduct y xStar) C₁))
    (hC₂bd : ∀ xStar : Fin n → Real,
      BddAbove (Set.image (fun y : Fin n → Real => dotProduct y xStar) C₂))
    (hδ : supportFunction C₁ = supportFunction C₂) : C₁ = C₂ := by
  have hrepr₁ :
      {x : Fin n → Real | ∀ xStar : Fin n → Real, dotProduct x xStar ≤ supportFunction C₁ xStar} =
        C₁ :=
    setOf_supportFunction_le_eq_of_isClosed (C := C₁) hC₁ hC₁closed hC₁ne hC₁bd
  have hrepr₂ :
      {x : Fin n → Real | ∀ xStar : Fin n → Real, dotProduct x xStar ≤ supportFunction C₂ xStar} =
        C₂ :=
    setOf_supportFunction_le_eq_of_isClosed (C := C₂) hC₂ hC₂closed hC₂ne hC₂bd
  calc
    C₁ = {x : Fin n → Real | ∀ xStar : Fin n → Real, dotProduct x xStar ≤ supportFunction C₁ xStar} := by
      simpa using hrepr₁.symm
    _ =
        {x : Fin n → Real | ∀ xStar : Fin n → Real, dotProduct x xStar ≤ supportFunction C₂ xStar} := by
      ext x
      simp [hδ]
    _ = C₂ := by simpa using hrepr₂

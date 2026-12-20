/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.MixedInfiniteRelaxation
public import ReasLib.Optimization.IntegerProgramming.ContinuousInfiniteRelaxation.Nonnegative
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import ReasLib.Optimization.IntegerProgramming.MixedInfiniteRelaxation.Minimality
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Minimal liftings with a fixed continuous coefficient function and the integer-translate
infimum construction for the Gomory–Johnson mixed-integer infinite relaxation. -/

noncomputable section

public section

open scoped IntegerVectorNotation

variable {q : ℕ}

/-- A lifting `π` of `ψ` is minimal when every valid pair `(π', ψ)` with `π' ≤ π` has `π' = π`. -/
class IsMinimalLiftingOf
    (f : Fin q → ℝ)
    (π ψ : (Fin q → ℝ) → ℝ) : Prop extends IsValidGomoryJohnsonPair f π ψ where
  /-- Every valid lifting of the same `ψ` that lies below `π` equals `π`. -/
  eq_of_le :
    ∀ {π' : (Fin q → ℝ) → ℝ},
      IsValidGomoryJohnsonPair f π' ψ →
      π' ≤ π →
      π' = π

/-- In a minimal valid Gomory–Johnson pair `(π, ψ)`, the integer coefficient `π` is
a minimal lifting when the continuous coefficient `ψ` is held fixed. -/
theorem IsMinimalValidGomoryJohnsonPair.toIsMinimalLiftingOf
    {f : Fin q → ℝ} {π ψ : (Fin q → ℝ) → ℝ}
    (hπψ : IsMinimalValidGomoryJohnsonPair f π ψ) :
    IsMinimalLiftingOf f π ψ := by
  refine
    { toIsValidGomoryJohnsonPair := hπψ.toIsValidGomoryJohnsonPair
      eq_of_le := ?_ }
  intro π' hπ' hle
  exact (hπψ.eq_of_le hπ' hle (fun r ↦ le_rfl)).1

/-- Pair minimality implies minimality of the lifting with the same continuous coefficient. -/
instance IsMinimalValidGomoryJohnsonPair.instIsMinimalLiftingOf
    {f : Fin q → ℝ} {π ψ : (Fin q → ℝ) → ℝ}
    [hπψ : IsMinimalValidGomoryJohnsonPair f π ψ] :
    IsMinimalLiftingOf f π ψ :=
  hπψ.toIsMinimalLiftingOf

/-- A valid lifting `pi_l` of `ψ` is minimal if each `pi_l d` is the least valid scalar
coefficient for the one-column relaxation in direction `d`. -/
theorem isMinimalLiftingOf_of_forall_isLeastOneColumnCoefficient
    (f : Fin q → ℝ) (ψ pi_l : (Fin q → ℝ) → ℝ)
    (hpi_l : ∀ d : Fin q → ℝ, IsLeastOneColumnCoefficient f ψ d (pi_l d))
    (hvalid : IsValidGomoryJohnsonPair f pi_l ψ) :
    IsMinimalLiftingOf f pi_l ψ := by
  refine
    { toIsValidGomoryJohnsonPair := hvalid
      eq_of_le := ?_ }
  intro π hπ hπ_le
  ext d
  exact le_antisymm (hπ_le d) ((hpi_l d).le (hπ.oneColumnCoefficientValid d))

/-- Every minimal lifting of `ψ` equals a valid lifting `pi_l` of `ψ` that attains the
least valid one-column coefficient in every direction. -/
theorem IsMinimalLiftingOf.eq_of_forall_isLeastOneColumnCoefficient
    (f : Fin q → ℝ) (ψ pi_l : (Fin q → ℝ) → ℝ)
    (hpi_l : ∀ d : Fin q → ℝ, IsLeastOneColumnCoefficient f ψ d (pi_l d))
    (hvalid : IsValidGomoryJohnsonPair f pi_l ψ)
    {π : (Fin q → ℝ) → ℝ} (hπ : IsMinimalLiftingOf f π ψ) :
    π = pi_l := by
  have hπvalid : IsValidGomoryJohnsonPair f π ψ := hπ.toIsValidGomoryJohnsonPair
  have hpi_l_le : pi_l ≤ π :=
    fun d ↦ (hpi_l d).le (hπvalid.oneColumnCoefficientValid d)
  exact (hπ.eq_of_le hvalid hpi_l_le).symm

/-- The trivial lifting evaluates at `r` to the infimum of `ψ` over all integer translates of `r`. -/
@[expose] def trivial_lifting
    (ψ : (Fin q → ℝ) → ℝ) : (Fin q → ℝ) → ℝ :=
  fun r ↦
    sInf <| Set.range fun w : Fin q → ℤ ↦ ψ (fun i ↦ r i + (w i : ℝ))

/-- `trivial_lifting ψ r` is the infimum of the integer translates of `ψ` through `r`. -/
@[simp] theorem trivial_lifting_apply
    (ψ : (Fin q → ℝ) → ℝ)
    (r : Fin q → ℝ) :
    trivial_lifting ψ r =
      sInf (Set.range fun w : Fin q → ℤ ↦ ψ (fun i ↦ r i + (w i : ℝ))) :=
  rfl

/-- Every positive error tolerance is realized by an integer translate whose `ψ`-value lies within
that tolerance above `trivial_lifting ψ r`. -/
private lemma exists_translate_lt_trivialLifting_add
    (ψ : (Fin q → ℝ) → ℝ)
    (r : Fin q → ℝ)
    {ε : ℝ}
    (hε : 0 < ε) :
    ∃ w : Fin q → ℤ, ψ (fun i ↦ r i + (w i : ℝ)) < trivial_lifting ψ r + ε := by
  let translates : Set ℝ := Set.range fun w : Fin q → ℤ ↦ ψ (fun i ↦ r i + (w i : ℝ))
  have htranslates : translates.Nonempty := by
    exact ⟨_, ⟨0, rfl⟩⟩
  rw [trivial_lifting_apply]
  -- Pick an element of the translate set that is `ε`-close to the infimum.
  rcases Real.lt_sInf_add_pos htranslates hε with ⟨a, ha, hw⟩
  rcases ha with ⟨w, rfl⟩
  exact ⟨w, by simpa [translates] using hw⟩

/-- If the translate value `ψ (r + w)` is nonnegative, then lowering the integer coefficient at
`r` to that translate value preserves mixed validity. -/
lemma replaceAtWithIntegerTranslateValid
    {f : Fin q → ℝ}
    {π ψ : (Fin q → ℝ) → ℝ}
    (hπψ : IsValidGomoryJohnsonPair f π ψ)
    (r : Fin q → ℝ)
    (w : Fin q → ℤ)
    (htrans_nonneg : 0 ≤ ψ (fun i ↦ r i + (w i : ℝ))) :
    IsValidGomoryJohnsonPair f
      (fun s ↦ if s = r then ψ (fun i ↦ r i + (w i : ℝ)) else π s) ψ := by
  refine
    { nonneg := ?_
      one_le := ?_ }
  · intro s
    by_cases hs : s = r
    · -- At the lowered point we use the assumed nonnegativity of the translate value.
      simp [hs, htrans_nonneg]
    · -- Away from `r`, the coefficients are unchanged.
      simp [hs, hπψ.nonneg s]
  · intro x y hxy
    let y' : (Fin q → ℝ) →₀ NNReal :=
      y + Finsupp.single (fun i ↦ r i + (w i : ℝ)) (x r : NNReal)
    have hy' :
        (x.erase r, y') ∈ mixed_integer_relaxation_set f :=
      eraseIntegerMassAddTranslate_mem_mixed_integer_relaxation_set r w hxy
    have hbase :
        1 ≤
          (x.erase r).sum (fun s n ↦ π s * (n : ℝ)) +
            y'.sum (fun s a ↦ ψ s * (a : ℝ)) :=
      hπψ.one_le hy'
    have hxdecomp : x = x.erase r + Finsupp.single r (x r) := by
      simpa using
        (Finsupp.update_eq_erase_add_single x r (x r))
    have herase :
        (x.erase r).sum
            (fun s n ↦
              (if s = r then ψ (fun i ↦ r i + (w i : ℝ)) else π s) * (n : ℝ)) =
          (x.erase r).sum (fun s n ↦ π s * (n : ℝ)) := by
      refine Finsupp.sum_congr ?_
      intro s hs
      have hsne : s ≠ r := by
        intro hsr
        have hs0 : (x.erase r) s ≠ 0 :=
          Finsupp.mem_support_iff.mp hs
        simp [hsr] at hs0
      simp [hsne]
    have hρsum :
        x.sum
            (fun s n ↦
              (if s = r then ψ (fun i ↦ r i + (w i : ℝ)) else π s) * (n : ℝ)) =
          (x.erase r).sum (fun s n ↦ π s * (n : ℝ)) +
            ψ (fun i ↦ r i + (w i : ℝ)) * (x r : ℝ) := by
      -- Only the coefficient at `r` changes, so the new integer sum is the old erased sum plus
      -- one translate term.
      rw [hxdecomp, Finsupp.sum_add_index]
      · rw [herase]
        simp
      · intro s
        simp
      · intro s a b
        simp [Nat.cast_add, left_distrib]
    have hy'sum :
        y'.sum (fun s a ↦ ψ s * (a : ℝ)) =
          y.sum (fun s a ↦ ψ s * (a : ℝ)) +
            ψ (fun i ↦ r i + (w i : ℝ)) * (x r : ℝ) := by
      -- The added continuous singleton contributes the same translate term to the `ψ`-sum.
      dsimp [y']
      rw [Finsupp.sum_add_index]
      · simp
      · intro s
        simp
      · intro s a b
        simp [NNReal.coe_add, left_distrib]
    calc
      1 ≤
          (x.erase r).sum (fun s n ↦ π s * (n : ℝ)) +
            y'.sum (fun s a ↦ ψ s * (a : ℝ)) := hbase
      _ =
          x.sum
              (fun s n ↦
                (if s = r then ψ (fun i ↦ r i + (w i : ℝ)) else π s) * (n : ℝ)) +
            y.sum (fun s a ↦ ψ s * (a : ℝ)) := by
              rw [hρsum, hy'sum]
              ring

/-- Replacing the coefficient at one column by any nonnegative upper bound of
`trivial_lifting ψ r` preserves mixed validity. -/
lemma replaceAtWithTrivialLiftingBoundValid
    {f : Fin q → ℝ}
    {π ψ : (Fin q → ℝ) → ℝ}
    (hπψ : IsValidGomoryJohnsonPair f π ψ)
    (r : Fin q → ℝ)
    (a : ℝ)
    (ha_nonneg : 0 ≤ a)
    (htrivial : trivial_lifting ψ r ≤ a) :
    IsValidGomoryJohnsonPair f
      (fun s ↦ if s = r then a else π s) ψ := by
  refine
    { nonneg := ?_
      one_le := ?_ }
  · intro s
    by_cases hs : s = r
    · -- At the replaced point we use the assumed nonnegativity of `a`.
      simp [hs, ha_nonneg]
    · -- Away from `r`, the original nonnegativity is unchanged.
      simp [hs, hπψ.nonneg s]
  · intro x y hxy
    -- Use a near-minimizing translate and absorb the approximation error.
    refine le_of_forall_pos_le_add ?_
    intro ε hε
    let δ : ℝ := ε / ((x r : ℝ) + 1)
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      positivity
    rcases exists_translate_lt_trivialLifting_add ψ r hδ_pos with ⟨w, hw⟩
    let y' : (Fin q → ℝ) →₀ NNReal :=
      y + Finsupp.single (fun i ↦ r i + (w i : ℝ)) (x r : NNReal)
    have hy' :
        (x.erase r, y') ∈ mixed_integer_relaxation_set f :=
      eraseIntegerMassAddTranslate_mem_mixed_integer_relaxation_set r w hxy
    have hbase :
        1 ≤
          (x.erase r).sum (fun s n ↦ π s * (n : ℝ)) +
            y'.sum (fun s a ↦ ψ s * (a : ℝ)) :=
      hπψ.one_le hy'
    have hxdecomp : x = x.erase r + Finsupp.single r (x r) := by
      simpa using
        (Finsupp.update_eq_erase_add_single x r (x r))
    have herase :
        (x.erase r).sum
            (fun s n ↦
              (if s = r then a else π s) * (n : ℝ)) =
          (x.erase r).sum (fun s n ↦ π s * (n : ℝ)) := by
      refine Finsupp.sum_congr ?_
      intro s hs
      have hsne : s ≠ r := by
        intro hsr
        have hs0 : (x.erase r) s ≠ 0 :=
          Finsupp.mem_support_iff.mp hs
        simp [hsr] at hs0
      simp [hsne]
    have hρsum :
        x.sum
            (fun s n ↦
              (if s = r then a else π s) * (n : ℝ)) =
          (x.erase r).sum (fun s n ↦ π s * (n : ℝ)) +
            a * (x r : ℝ) := by
      -- Only the coefficient at `r` is modified, so the integer part splits into the erased sum
      -- and the new coefficient at `r`.
      rw [hxdecomp, Finsupp.sum_add_index]
      · rw [herase]
        simp
      · intro s
        simp
      · intro s a b
        simp [Nat.cast_add, left_distrib]
    have hy'sum :
        y'.sum (fun s a ↦ ψ s * (a : ℝ)) =
          y.sum (fun s a ↦ ψ s * (a : ℝ)) +
            ψ (fun i ↦ r i + (w i : ℝ)) * (x r : ℝ) := by
      -- The transported continuous singleton contributes exactly the translate term.
      dsimp [y']
      rw [Finsupp.sum_add_index]
      · simp
      · intro s
        simp
      · intro s a b
        simp [NNReal.coe_add, left_distrib]
    have hx_nonneg : 0 ≤ (x r : ℝ) := by
      exact_mod_cast Nat.zero_le (x r)
    have hwle : ψ (fun i ↦ r i + (w i : ℝ)) ≤ a + δ := by
      -- The near-minimizer sits above the infimum but within the chosen tolerance.
      exact le_of_lt <|
        lt_of_lt_of_le hw <|
          by
            simpa [add_comm, add_left_comm, add_assoc] using
              add_le_add_right htrivial δ
    have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
    have hδmul : δ * (x r : ℝ) ≤ ε := by
      have hx_le : (x r : ℝ) ≤ (x r : ℝ) + 1 := by
        linarith
      calc
        δ * (x r : ℝ) ≤ δ * ((x r : ℝ) + 1) := by
          exact mul_le_mul_of_nonneg_left hx_le hδ_nonneg
        _ = ε := by
          dsimp [δ]
          have hden_pos : 0 < ((x r : ℝ) + 1) := by positivity
          have hden : ((x r : ℝ) + 1) ≠ 0 := ne_of_gt hden_pos
          field_simp [hden]
    have happrox :
        ψ (fun i ↦ r i + (w i : ℝ)) * (x r : ℝ) ≤
          a * (x r : ℝ) + ε := by
      calc
        ψ (fun i ↦ r i + (w i : ℝ)) * (x r : ℝ) ≤
            (a + δ) * (x r : ℝ) := by
              exact mul_le_mul_of_nonneg_right hwle hx_nonneg
        _ = a * (x r : ℝ) + δ * (x r : ℝ) := by ring
        _ ≤ a * (x r : ℝ) + ε := by
              linarith
    have hbase' :
        1 ≤
          (x.erase r).sum (fun s n ↦ π s * (n : ℝ)) +
            y.sum (fun s a ↦ ψ s * (a : ℝ)) +
              ψ (fun i ↦ r i + (w i : ℝ)) * (x r : ℝ) := by
      -- Rewrite the transported continuous sum back into the original `y`-sum plus one translate.
      rw [hy'sum] at hbase
      simpa [add_assoc, add_left_comm, add_comm] using hbase
    calc
      1 ≤
          (x.erase r).sum (fun s n ↦ π s * (n : ℝ)) +
            y.sum (fun s a ↦ ψ s * (a : ℝ)) +
              ψ (fun i ↦ r i + (w i : ℝ)) * (x r : ℝ) := hbase'
      _ ≤
          (x.erase r).sum (fun s n ↦ π s * (n : ℝ)) +
            y.sum (fun s a ↦ ψ s * (a : ℝ)) +
              (a * (x r : ℝ) + ε) := by
                linarith
      _ =
          x.sum
              (fun s n ↦
                (if s = r then a else π s) * (n : ℝ)) +
            y.sum (fun s a ↦ ψ s * (a : ℝ)) + ε := by
              rw [hρsum]
              ring

/-- When `trivial_lifting ψ r` already lies below `π r` and is nonnegative, one can choose a
nonnegative intermediate coefficient strictly between them. -/
private lemma existsUpperBoundBetweenTrivialAndPi
    {ψ π : (Fin q → ℝ) → ℝ}
    (r : Fin q → ℝ)
    (htrivial_nonneg : 0 ≤ trivial_lifting ψ r)
    (htrivial_lt : trivial_lifting ψ r < π r) :
    ∃ a : ℝ, 0 ≤ a ∧ trivial_lifting ψ r ≤ a ∧ a < π r := by
  refine ⟨(trivial_lifting ψ r + π r) / 2, ?_⟩
  constructor
  · -- The midpoint is nonnegative because the lower endpoint already is.
    linarith
  constructor
  · -- The midpoint lies above `trivial_lifting ψ r`.
    linarith
  · -- The midpoint still lies strictly below `π r`.
    linarith

/-- For any positive tolerance `ε`, integer translates of the columns of `x` can be chosen
so that the translated `ψ`-sum is at most the weighted trivial-lifting sum plus `ε`. -/
private lemma existsTranslateChoiceWeightedApprox
    (ψ : (Fin q → ℝ) → ℝ)
    (x : (Fin q → ℝ) →₀ ℕ)
    {ε : ℝ}
    (hε : 0 < ε) :
    ∃ σ : (Fin q → ℝ) → (Fin q → ℤ),
      x.sum (fun r n ↦ ψ (fun i ↦ r i + (σ r i : ℝ)) * (n : ℝ)) ≤
        x.sum (fun r n ↦ trivial_lifting ψ r * (n : ℝ)) + ε := by
  classical
  let totalMass : ℝ := x.sum (fun _ n ↦ (n : ℝ))
  let δ : ℝ := ε / (totalMass + 1)
  have hmass_nonneg : 0 ≤ totalMass := by
    dsimp [totalMass]
    refine Finsupp.sum_nonneg ?_
    intro r hr
    exact_mod_cast Nat.zero_le (x r)
  have hδ_pos : 0 < δ := by
    have hden_pos : 0 < totalMass + 1 := by
      linarith
    dsimp [δ]
    exact div_pos hε hden_pos
  have hchoose :
      ∀ r : Fin q → ℝ, ∃ w : Fin q → ℤ, ψ (fun i ↦ r i + (w i : ℝ)) < trivial_lifting ψ r + δ := by
    intro r
    exact exists_translate_lt_trivialLifting_add ψ r hδ_pos
  choose σ hσ using hchoose
  refine ⟨σ, ?_⟩
  have hpoint :
      ∀ r : Fin q → ℝ,
        ψ (fun i ↦ r i + (σ r i : ℝ)) * (x r : ℝ) ≤
          trivial_lifting ψ r * (x r : ℝ) + δ * (x r : ℝ) := by
    intro r
    have hx_nonneg : 0 ≤ (x r : ℝ) := by
      exact_mod_cast Nat.zero_le (x r)
    have hσle :
        ψ (fun i ↦ r i + (σ r i : ℝ)) ≤ trivial_lifting ψ r + δ :=
      le_of_lt (hσ r)
    calc
      ψ (fun i ↦ r i + (σ r i : ℝ)) * (x r : ℝ) ≤
          (trivial_lifting ψ r + δ) * (x r : ℝ) := by
            exact mul_le_mul_of_nonneg_right hσle hx_nonneg
      _ = trivial_lifting ψ r * (x r : ℝ) + δ * (x r : ℝ) := by
            ring
  have hsplit :
      x.sum (fun r n ↦ trivial_lifting ψ r * (n : ℝ) + δ * (n : ℝ)) =
        x.sum (fun r n ↦ trivial_lifting ψ r * (n : ℝ)) +
          δ * x.sum (fun _ n ↦ (n : ℝ)) := by
    -- Expand the weighted sum once so the approximation error is grouped into `δ * totalMass`.
    rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, Finset.sum_add_distrib]
    rw [← Finset.mul_sum]
  have hδmul :
      δ * x.sum (fun _ n ↦ (n : ℝ)) ≤ ε := by
    have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
    have hmass_le :
        x.sum (fun _ n ↦ (n : ℝ)) ≤ x.sum (fun _ n ↦ (n : ℝ)) + 1 := by
      linarith
    calc
      δ * x.sum (fun _ n ↦ (n : ℝ)) ≤
          δ * (x.sum (fun _ n ↦ (n : ℝ)) + 1) := by
            exact mul_le_mul_of_nonneg_left hmass_le hδ_nonneg
      _ = ε := by
            dsimp [δ, totalMass]
            have hden_pos :
                0 < x.sum (fun _ n ↦ (n : ℝ)) + 1 := by
              have : 0 ≤ x.sum (fun _ n ↦ (n : ℝ)) := by
                refine Finsupp.sum_nonneg ?_
                intro r hr
                exact_mod_cast Nat.zero_le (x r)
              linarith
            have hden_ne :
                x.sum (fun _ n ↦ (n : ℝ)) + 1 ≠ 0 :=
              ne_of_gt hden_pos
            field_simp [hden_ne]
  -- Sum the pointwise approximation bounds over the finite support of `x`.
  rw [Finsupp.sum, Finsupp.sum]
  calc
    Finset.sum x.support (fun r ↦ ψ (fun i ↦ r i + (σ r i : ℝ)) * (x r : ℝ)) ≤
        Finset.sum x.support
          (fun r ↦ trivial_lifting ψ r * (x r : ℝ) + δ * (x r : ℝ)) := by
            exact Finset.sum_le_sum fun r _ ↦ hpoint r
    _ = x.sum (fun r n ↦ trivial_lifting ψ r * (n : ℝ)) +
          δ * x.sum (fun _ n ↦ (n : ℝ)) := hsplit
    _ ≤ x.sum (fun r n ↦ trivial_lifting ψ r * (n : ℝ)) + ε := by
          linarith

/-- The trivial lifting satisfies the mixed cut inequality whenever `ψ`
is valid for the continuous relaxation `R_f`. -/
private lemma trivialLiftingOneLeOfContinuousValid
    {f : Fin q → ℝ}
    {ψ : (Fin q → ℝ) → ℝ}
    (hψ : IsValidFunctionForContinuousInfiniteRelaxation f ψ)
    {x : (Fin q → ℝ) →₀ ℕ}
    {y : (Fin q → ℝ) →₀ NNReal}
    (hxy : (x, y) ∈ mixed_integer_relaxation_set f) :
    1 ≤
      x.sum (fun r n ↦ trivial_lifting ψ r * (n : ℝ)) +
        y.sum (fun r a ↦ ψ r * (a : ℝ)) := by
  -- Transport all integer mass to the continuous side and absorb the approximation error.
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  rcases existsTranslateChoiceWeightedApprox ψ x hε with ⟨σ, happrox⟩
  let yσ : (Fin q → ℝ) →₀ NNReal :=
    y + x.sum (fun r n ↦ Finsupp.single (fun i ↦ r i + (σ r i : ℝ)) (n : NNReal))
  have hyσ :
      yσ ∈ continuous_infinite_relaxation_feasible_set f := by
    exact transportIntegerMassToContinuousFeasible (σ := σ) hxy
  have hbase :
      1 ≤ yσ.sum (fun r a ↦ ψ r * (a : ℝ)) :=
    continuous_infinite_valid_function_one_le hψ hyσ
  have hyσsum :
      yσ.sum (fun r a ↦ ψ r * (a : ℝ)) =
        y.sum (fun r a ↦ ψ r * (a : ℝ)) +
          x.sum (fun r n ↦ ψ (fun i ↦ r i + (σ r i : ℝ)) * (n : ℝ)) := by
    -- Rewrite the transported continuous sum into the original continuous part plus the chosen
    -- translated integer contribution.
    simpa [yσ] using transportedContinuousAssignmentCutSum ψ σ x y
  have hbase' :
      1 ≤
        y.sum (fun r a ↦ ψ r * (a : ℝ)) +
          x.sum (fun r n ↦ ψ (fun i ↦ r i + (σ r i : ℝ)) * (n : ℝ)) := by
    simpa [hyσsum] using hbase
  calc
    1 ≤
        y.sum (fun r a ↦ ψ r * (a : ℝ)) +
          x.sum (fun r n ↦ ψ (fun i ↦ r i + (σ r i : ℝ)) * (n : ℝ)) := hbase'
    _ ≤
        y.sum (fun r a ↦ ψ r * (a : ℝ)) +
          (x.sum (fun r n ↦ trivial_lifting ψ r * (n : ℝ)) + ε) := by
            linarith
    _ =
        x.sum (fun r n ↦ trivial_lifting ψ r * (n : ℝ)) +
          y.sum (fun r a ↦ ψ r * (a : ℝ)) + ε := by
            ring

/-- The trivial lifting is pointwise nonnegative because every integer
translate of a continuous-valid function is nonnegative. -/
private lemma trivialLiftingNonnegativeOfContinuousValid
    {f : Fin q → ℝ}
    {ψ : (Fin q → ℝ) → ℝ}
    (hψ : IsValidFunctionForContinuousInfiniteRelaxation f ψ)
    (r : Fin q → ℝ) :
    0 ≤ trivial_lifting ψ r := by
  rw [trivial_lifting_apply]
  refine le_csInf ?_ ?_
  · -- The translate set is nonempty, for instance by taking the zero integer vector.
    exact ⟨_, ⟨0, rfl⟩⟩
  · intro t ht
    rcases ht with ⟨w, rfl⟩
    -- Every translate is another point of `ℝ^q`, so the global nonnegativity theorem applies.
    exact continuousValidFunctionNonnegative hψ (fun i ↦ r i + (w i : ℝ))

/-- If `ψ` is valid for the continuous relaxation `R_f`, then the trivial lifting assigns
nonnegative coefficients to integer columns and satisfies the mixed cut inequality for `f`. -/
private theorem trivialLiftingIsLiftingOfContinuousValid
    {f : Fin q → ℝ}
    {ψ : (Fin q → ℝ) → ℝ}
    (hψ : IsValidFunctionForContinuousInfiniteRelaxation f ψ) :
    IsValidGomoryJohnsonPair f (trivial_lifting ψ) ψ := by
  refine
    { nonneg := ?_
      one_le := ?_ }
  · intro r
    -- The infimum of the nonnegative translate values is itself nonnegative.
    exact trivialLiftingNonnegativeOfContinuousValid hψ r
  · intro x y hxy
    -- The global transport route already proves the mixed cut inequality.
    exact trivialLiftingOneLeOfContinuousValid hψ hxy

/-- If `ψ` admits a minimal lifting, then `trivial_lifting ψ` is pointwise nonnegative. -/
private lemma trivialLiftingNonnegativeOfExistsMinimal
    {f : Fin q → ℝ}
    {ψ : (Fin q → ℝ) → ℝ}
    (hexists : ∃ π : (Fin q → ℝ) → ℝ, IsMinimalLiftingOf f π ψ)
    (r : Fin q → ℝ) :
    0 ≤ trivial_lifting ψ r := by
  rcases hexists with ⟨π, hπ⟩
  -- Defer the pointwise nonnegativity to the direct validity theorem for the trivial lifting.
  exact
    (trivialLiftingIsLiftingOfContinuousValid
      (hψ := IsValidGomoryJohnsonPair.toContinuousValidFunction
        hπ.toIsValidGomoryJohnsonPair)).nonneg r

/-- Every minimal lifting `π` of a valid function `ψ` is pointwise bounded
above by the trivial lifting of `ψ`. -/
theorem minimal_lifting_le_trivial_lifting
    (f : Fin q → ℝ)
    (ψ π : (Fin q → ℝ) → ℝ)
    (hπ : IsMinimalLiftingOf f π ψ) :
    π ≤ trivial_lifting ψ := by
  intro r
  by_contra hlt
  -- A nonnegative intermediate coefficient would contradict minimality.
  by_cases htrivial_nonneg : 0 ≤ trivial_lifting ψ r
  · have hstrict : trivial_lifting ψ r < π r :=
      lt_of_not_ge hlt
    rcases existsUpperBoundBetweenTrivialAndPi r htrivial_nonneg hstrict with
      ⟨a, ha_nonneg, htrivial_le, ha_lt⟩
    let ρ : (Fin q → ℝ) → ℝ := fun s ↦ if s = r then a else π s
    have hρvalid : IsValidGomoryJohnsonPair f ρ ψ :=
      replaceAtWithTrivialLiftingBoundValid hπ.toIsValidGomoryJohnsonPair r a ha_nonneg htrivial_le
    have hle : ρ ≤ π := by
      intro s
      by_cases hs : s = r
      · -- At the distinguished column, the midpoint coefficient is strictly smaller than `π r`.
        simpa [ρ, hs] using le_of_lt ha_lt
      · -- Away from `r`, the replacement leaves the lifting unchanged.
        simp [ρ, hs]
    have heq := hπ.eq_of_le hρvalid hle
    have hpoint := congrArg (fun τ : (Fin q → ℝ) → ℝ ↦ τ r) heq
    have hr_eq : a = π r := by
      simpa [ρ] using hpoint
    linarith
  · -- A minimal lifting recovers continuous validity, which makes the trivial lifting nonnegative.
    exact htrivial_nonneg (trivialLiftingNonnegativeOfExistsMinimal ⟨π, hπ⟩ r)

/-- In a minimal valid Gomory–Johnson pair, if the continuous coefficients at `r` and
`z - f - r` sum to the coefficient at `z - f` and that coefficient is one for an integer
vector `z`, then the integer coefficient at `r` equals the trivial lifting there,
the infimum of `ψ` over all integer translates of `r`. -/
theorem IsMinimalValidGomoryJohnsonPair.pi_eq_trivial_lifting_of_touching_sum_eq_one
    {f : Fin q → ℝ} {π ψ : (Fin q → ℝ) → ℝ}
    (hπψ : IsMinimalValidGomoryJohnsonPair f π ψ)
    (r : Fin q → ℝ) (z : Fin q → ℤ)
    (hsum : ψ r + ψ ((fun i ↦ (z i : ℝ)) - f - r) = ψ ((fun i ↦ (z i : ℝ)) - f))
    (hone : ψ ((fun i ↦ (z i : ℝ)) - f) = 1) :
    π r = trivial_lifting ψ r := by
  have hpi_eq_psi : π r = ψ r := hπψ.pi_eq_psi_of_touching_sum_eq_one r z hsum hone
  have hpi_le_trivial : π r ≤ trivial_lifting ψ r :=
    minimal_lifting_le_trivial_lifting f ψ π hπψ.toIsMinimalLiftingOf r
  have htrivial_le_psi : trivial_lifting ψ r ≤ ψ r := by
    rw [trivial_lifting_apply]
    refine csInf_le ?_ ?_
    · -- Nonnegativity of the continuous coefficient bounds the translate values below.
      refine ⟨0, ?_⟩
      rintro _ ⟨w, rfl⟩
      exact hπψ.psi_nonnegative (fun i ↦ r i + (w i : ℝ))
    · -- The untranslated value occurs at the zero integer vector.
      exact ⟨0, by simp⟩
  exact le_antisymm hpi_le_trivial (htrivial_le_psi.trans_eq hpi_eq_psi.symm)

/-- If `ψ` admits a minimal lifting, then `trivial_lifting ψ` is itself a
valid Gomory--Johnson lifting of `ψ`. -/
theorem trivialLiftingIsLiftingOfExistsMinimal
    {f : Fin q → ℝ}
    {ψ : (Fin q → ℝ) → ℝ}
    (hexists : ∃ π : (Fin q → ℝ) → ℝ, IsMinimalLiftingOf f π ψ) :
    IsValidGomoryJohnsonPair f (trivial_lifting ψ) ψ := by
  rcases hexists with ⟨π, hπ⟩
  -- The existence hypothesis is only used to recover continuous validity of `ψ`.
  simpa using
    (trivialLiftingIsLiftingOfContinuousValid
      (hψ := IsValidGomoryJohnsonPair.toContinuousValidFunction hπ.toIsValidGomoryJohnsonPair))

/-- If `ψ` is a valid function for the continuous relaxation `R_f`, then the trivial lifting of `ψ`
is a Gomory–Johnson lifting of `ψ`. -/
theorem trivial_lifting_is_lifting
    (f : Fin q → ℝ)
    (ψ : (Fin q → ℝ) → ℝ)
    (hψ : IsValidFunctionForContinuousInfiniteRelaxation f ψ) :
    IsValidGomoryJohnsonPair f (trivial_lifting ψ) ψ := by
  simpa using trivialLiftingIsLiftingOfContinuousValid (f := f) (ψ := ψ) hψ

/-- Scalar Gomory–Johnson validity is validity in dimension one with constant shift `f` and
coefficient functions evaluated at coordinate zero. -/
abbrev IsValidGomoryJohnsonPairOnR (f : ℝ) (π ψ : ℝ → ℝ) : Prop :=
  IsValidGomoryJohnsonPair (fun _ : Fin 1 ↦ f) (fun r : Fin 1 → ℝ ↦ π (r 0)) (fun r : Fin 1 → ℝ ↦ ψ (r 0))

/-- Scalar minimal lifting is minimality with `ψ` fixed in dimension one, with constant shift `f`
and coefficient functions evaluated at coordinate zero. -/
abbrev IsMinimalLiftingOfOnR (f : ℝ) (π ψ : ℝ → ℝ) : Prop :=
  IsMinimalLiftingOf (fun _ : Fin 1 ↦ f) (fun r : Fin 1 → ℝ ↦ π (r 0)) (fun r : Fin 1 → ℝ ↦ ψ (r 0))

/-- The scalar trivial lifting evaluates the one-dimensional translate infimum on constant
vectors, with `ψ` applied at coordinate zero. -/
@[expose] def trivial_lifting_on_R (ψ : ℝ → ℝ) : ℝ → ℝ :=
  fun r ↦ trivial_lifting (fun s : Fin 1 → ℝ ↦ ψ (s 0)) (fun _ ↦ r)

/-- A scalar Gomory–Johnson pair is valid exactly when the corresponding pair in dimension one
is valid at the constant shift. -/
theorem isValidGomoryJohnsonPairOnR_iff {f : ℝ} {π ψ : ℝ → ℝ} :
    IsValidGomoryJohnsonPairOnR f π ψ ↔
      IsValidGomoryJohnsonPair
        (fun _ : Fin 1 ↦ f)
        (fun r : Fin 1 → ℝ ↦ π (r 0))
        (fun r : Fin 1 → ℝ ↦ ψ (r 0)) :=
  Iff.rfl

/-- A scalar lifting is minimal with `ψ` fixed exactly when the corresponding lifting in
dimension one is minimal with the same coefficient function fixed. -/
theorem isMinimalLiftingOfOnR_iff {f : ℝ} {π ψ : ℝ → ℝ} :
    IsMinimalLiftingOfOnR f π ψ ↔
      IsMinimalLiftingOf
        (fun _ : Fin 1 ↦ f)
        (fun r : Fin 1 → ℝ ↦ π (r 0))
        (fun r : Fin 1 → ℝ ↦ ψ (r 0)) :=
  Iff.rfl

/-- At `r`, the scalar trivial lifting is the one-dimensional trivial lifting evaluated on
the constant vector with value `r`. -/
@[simp] theorem trivial_lifting_on_R_apply
    (ψ : ℝ → ℝ)
    (r : ℝ) :
    trivial_lifting_on_R ψ r =
      trivial_lifting (fun s : Fin 1 → ℝ ↦ ψ (s 0)) (fun _ ↦ r) :=
  rfl

/-- A one-dimensional minimal lifting on `ℝ` is a one-dimensional valid Gomory--Johnson pair. -/
private theorem instIsValidGomoryJohnsonPairOnROfMinimal
    {f : ℝ} {π ψ : ℝ → ℝ} [hπ : IsMinimalLiftingOfOnR f π ψ] :
    IsValidGomoryJohnsonPairOnR f π ψ :=
  hπ.toIsValidGomoryJohnsonPair

/-- Minimality on `ℝ` can be used through pointwise domination among one-dimensional valid
Gomory--Johnson pairs. -/
theorem isMinimalLiftingOfOnR_eq_of_le
    {f : ℝ} {π π' ψ : ℝ → ℝ}
    (hπ : IsMinimalLiftingOfOnR f π ψ)
    (hπ' : IsValidGomoryJohnsonPairOnR f π' ψ)
    (hle : ∀ r : ℝ, π' r ≤ π r) :
    π' = π := by
  have hle' : ∀ r : Fin 1 → ℝ, π' (r 0) ≤ π (r 0) := fun r ↦ hle (r 0)
  have hEq : (fun r : Fin 1 → ℝ ↦ π' (r 0)) = fun r : Fin 1 → ℝ ↦ π (r 0) :=
    hπ.eq_of_le hπ' hle'
  ext r
  exact congrFun hEq (fun _ ↦ r)

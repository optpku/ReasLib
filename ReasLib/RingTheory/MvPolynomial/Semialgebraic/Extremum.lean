/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.MvPolynomial.Semialgebraic.Operations
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Sum

/-!
# Supremum and infimum of semialgebraic functions

Taking the pointwise supremum or infimum of a semialgebraic objective over a
semialgebraic parameter set gives a semialgebraic graph of finite values. A real
candidate is characterized by being an upper or lower bound and by having an
objective value on the other side of every strictly weaker bound.

The graph results take extrema in `EReal`. The corresponding function results
take the supremum in `WithTop ℝ` for a nonempty parameter set and the infimum
in `WithTop ℝ` when the objective values are bounded below at each input.
-/

public section

universe u v

/-- A strict comparison of a semialgebraic function value and a
real coordinate is semialgebraic in either orientation. -/
private lemma semialgebraicStrictValue {ι α : Type*} [Finite ι] [Finite α]
    {f : (ι → ℝ) → WithTop ℝ} (hf : Function.isSemialgebraic f)
    (r : ι → α) (k : α) (upper : Bool) :
    Set.isSemialgebraic {x : α → ℝ | if upper then (x k : WithTop ℝ) < f (x ∘ r)
      else f (x ∘ r) < (x k : WithTop ℝ)} := by
  -- Compare finite values using a polynomial test, and handle `⊤` separately.
  let a : MvPolynomial (Sum α Unit) ℝ := .X (.inl k)
  let b : MvPolynomial (Sum α Unit) ℝ := .X (.inr ())
  let p := if upper then a - b else b - a
  have hFinite := Set.isSemialgebraic_exists_block
    (Set.isSemialgebraic_binary (Function.isSemialgebraic_value_eq_coord hf (Sum.inl ∘ r) (Sum.inr ()))
      (Set.isSemialgebraic_of_strict_test p) And)
  have hTop := Set.isSemialgebraic_preimage r (Function.isSemialgebraic_top_locus hf)
  refine (Set.isSemialgebraic_binary hFinite hTop (fun P Q ↦ P ∨ (upper = true ∧ Q))).congr ?_
  intro x
  simp only [Set.mem_ofPred_eq, p, a, b, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  generalize f (fun i ↦ x (r i)) = z
  cases upper <;> cases z using WithTop.recTopCoe
  · simp
  · simp only [WithTop.coe_inj, Bool.false_eq_true, ↓reduceIte, map_sub, MvPolynomial.eval_X,
      Sum.elim_inr, Sum.elim_inl, sub_neg, WithTop.coe_ne_top, and_self, or_false,
      WithTop.coe_lt_coe]
    exact ⟨fun ⟨y, hy, hlt⟩ ↦ hy ▸ hlt, fun hlt ↦ ⟨fun _ ↦ _, rfl, hlt⟩⟩
  · simp
  · simp only [WithTop.coe_inj, ↓reduceIte, map_sub, MvPolynomial.eval_X, Sum.elim_inl,
      Sum.elim_inr, sub_neg, WithTop.coe_ne_top, and_false, or_false, WithTop.coe_lt_coe]
    exact ⟨fun ⟨y, hy, hlt⟩ ↦ hy ▸ hlt, fun hlt ↦ ⟨fun _ ↦ _, rfl, hlt⟩⟩

/-- The strict-cut relation for either extremum is semialgebraic. -/
private lemma semialgebraicExtremumCut {ι κ : Type*} [Finite ι] [Finite κ]
    (objective : (Sum ι κ → ℝ) → WithTop ℝ) {params : Set (κ → ℝ)}
    (hObj : Function.isSemialgebraic objective) (hPar : params.isSemialgebraic) (upper : Bool) :
    Set.isSemialgebraic {x : Option ι → ℝ |
      (∀ y ∈ params, ¬ (if upper then (x none : WithTop ℝ) < objective (Sum.elim (x ∘ some) y)
        else objective (Sum.elim (x ∘ some) y) < (x none : WithTop ℝ))) ∧
      ∀ t : ℝ, (if upper then t < x none else x none < t) → ∃ y ∈ params,
        if upper then (t : WithTop ℝ) < objective (Sum.elim (x ∘ some) y)
        else objective (Sum.elim (x ∘ some) y) < (t : WithTop ℝ)} := by
  -- Project the set of inputs and thresholds for which some parameter beats the threshold.
  let r : Sum ι κ → Sum (Option ι) κ := Sum.map some id
  have hViolation := Set.isSemialgebraic_binary (Set.isSemialgebraic_preimage Sum.inr hPar)
    (semialgebraicStrictValue hObj r (Sum.inl none) upper) And
  have hWitness := Set.isSemialgebraic_exists_block hViolation
  have hBound := Set.isSemialgebraic_binary hWitness hWitness (fun p _ ↦ ¬p)
  -- Quantify over all stricter thresholds for the approximation half of the cut.
  let threshold : Option ι → Sum (Option ι) Unit := Option.elim' (Sum.inr ()) (Sum.inl ∘ some)
  let t : MvPolynomial (Sum (Option ι) Unit) ℝ := .X (.inr ())
  let z : MvPolynomial (Sum (Option ι) Unit) ℝ := .X (.inl none)
  have hApproach := Set.isSemialgebraic_forall_block (Set.isSemialgebraic_binary
    (Set.isSemialgebraic_of_strict_test (if upper then t - z else z - t))
    (Set.isSemialgebraic_preimage threshold hWitness) (· → ·))
  refine (Set.isSemialgebraic_binary hBound hApproach And).congr ?_
  intro x
  have pick (a : Option ι → ℝ) (y : κ → ℝ) :
      (fun i ↦ Sum.elim a y (r i)) = Sum.elim (fun i ↦ a (some i)) y := by
    funext i
    cases i <;> rfl
  simp only [Set.mem_ofPred_eq, Function.comp_def, pick, Sum.elim_inl, Sum.elim_inr,
    not_exists, not_and]
  refine and_congr Iff.rfl ?_
  cases upper <;>
    simp only [Bool.false_eq_true, ↓reduceIte, MvPolynomial.eval_sub, t, z,
      MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, sub_neg]
  all_goals exact ⟨fun h a ↦ h (fun _ ↦ a), fun h y ↦ h (y ())⟩

/-- A finite candidate is a least upper bound if it bounds the set
and every real test below it is exceeded. -/
private lemma isLUB_iff_realCut {α : Type*} [LinearOrder α] (e : ℝ → α) (he : StrictMono e)
    {t : ℝ} {S : Set α} (hd : ∀ z < e t, ∃ b < t, z ≤ e b) :
    IsLUB S (e t) ↔ (∀ a ∈ S, ¬ e t < a) ∧ ∀ b < t, ∃ a ∈ S, e b < a := by
  -- A smaller upper bound contradicts the approximation witness at an intervening test.
  constructor
  · intro h
    refine ⟨fun a ha ↦ not_lt_of_ge (h.1 ha), fun b hb ↦ ?_⟩
    by_contra! hn
    exact (he hb).not_ge (h.2 hn)
  · rintro ⟨hb, hw⟩
    refine ⟨fun a ha ↦ le_of_not_gt (hb a ha), fun z hz ↦ le_of_not_gt (fun h ↦ ?_)⟩
    obtain ⟨b, hbt, hzb⟩ := hd z h
    obtain ⟨a, ha, hba⟩ := hw b hbt
    exact (hzb.trans_lt hba).not_ge (hz ha)

/-- A finite candidate is a greatest lower bound if it bounds the set
and there is a value below every real test above it. -/
private lemma isGLB_iff_realCut {α : Type*} [LinearOrder α] (e : ℝ → α) (he : StrictMono e)
    {t : ℝ} {S : Set α} (hd : ∀ z, e t < z → ∃ b, t < b ∧ e b ≤ z) :
    IsGLB S (e t) ↔ (∀ a ∈ S, ¬ a < e t) ∧ ∀ b, t < b → ∃ a ∈ S, a < e b := by
  -- A larger lower bound contradicts the approximation witness at an intervening test.
  constructor
  · intro h
    refine ⟨fun a ha ↦ not_lt_of_ge (h.1 ha), fun b hb ↦ ?_⟩
    by_contra! hn
    exact (he hb).not_ge (h.2 hn)
  · rintro ⟨hb, hw⟩
    refine ⟨fun a ha ↦ le_of_not_gt (hb a ha), fun z hz ↦ le_of_not_gt (fun h ↦ ?_)⟩
    obtain ⟨b, hbt, hbz⟩ := hd z h
    obtain ⟨a, ha, hab⟩ := hw b hbt
    exact (hab.trans_le hbz).not_ge (hz ha)

/-- Least upper bounds of `EReal` images are detected by real cuts
against the original `WithTop ℝ` values. -/
private lemma ereal_sSup_eq_coe_iff {α : Type*} (f : α → WithTop ℝ) (S : Set α) (t : ℝ) :
    sSup ((fun x ↦ (WithBot.some (f x) : EReal)) '' S) = (t : EReal) ↔
      (∀ y ∈ S, ¬ (t : WithTop ℝ) < f y) ∧
      ∀ b < t, ∃ y ∈ S, (b : WithTop ℝ) < f y := by
  -- Real tests cover the finite comparison points, as well as `⊥` below the candidate.
  have hd : ∀ z : EReal, z < (t : EReal) → ∃ b : ℝ, b < t ∧ z ≤ (b : EReal) := by
    intro z hz
    cases z using EReal.rec with
    | bot => exact ⟨t - 1, sub_lt_self _ zero_lt_one, bot_le⟩
    | coe b => exact ⟨b, EReal.coe_lt_coe_iff.mp hz, le_rfl⟩
    | top => exact (not_lt_of_ge le_top hz).elim
  have hs := isLUB_sSup ((fun x ↦ (WithBot.some (f x) : EReal)) '' S)
  have hEq : _ = (t : EReal) ↔ IsLUB ((fun x ↦ (WithBot.some (f x) : EReal)) '' S) (t : EReal) :=
    ⟨fun h ↦ h ▸ hs, fun h ↦ hs.unique h⟩
  refine hEq.trans ((isLUB_iff_realCut Real.toEReal EReal.coe_strictMono hd).trans ?_)
  constructor
  · rintro ⟨hBound, hApproach⟩
    refine ⟨fun y hy hlt ↦ hBound _ ⟨y, hy, rfl⟩ (WithBot.coe_lt_coe.mpr hlt), ?_⟩
    intro b hb
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := hApproach b hb
    exact ⟨y, hy, WithBot.coe_lt_coe.mp hlt⟩
  · rintro ⟨hBound, hApproach⟩
    constructor
    · rintro _ ⟨y, hy, rfl⟩ hlt
      exact hBound y hy (WithBot.coe_lt_coe.mp hlt)
    · intro b hb
      obtain ⟨y, hy, hlt⟩ := hApproach b hb
      exact ⟨_, ⟨y, hy, rfl⟩, WithBot.coe_lt_coe.mpr hlt⟩

/-- Greatest lower bounds of `EReal` images are detected by real cuts
against the original `WithTop ℝ` values. -/
private lemma ereal_sInf_eq_coe_iff {α : Type*} (f : α → WithTop ℝ) (S : Set α) (t : ℝ) :
    sInf ((fun x ↦ (WithBot.some (f x) : EReal)) '' S) = (t : EReal) ↔
      (∀ y ∈ S, ¬ f y < (t : WithTop ℝ)) ∧
      ∀ b, t < b → ∃ y ∈ S, f y < (b : WithTop ℝ) := by
  -- Real tests cover the finite comparison points, as well as `⊤` above the candidate.
  have hd : ∀ z : EReal, (t : EReal) < z → ∃ b : ℝ, t < b ∧ (b : EReal) ≤ z := by
    intro z hz
    cases z using EReal.rec with
    | bot => exact (not_lt_of_ge bot_le hz).elim
    | coe b => exact ⟨b, EReal.coe_lt_coe_iff.mp hz, le_rfl⟩
    | top => exact ⟨t + 1, lt_add_of_pos_right _ zero_lt_one, le_top⟩
  have hs := isGLB_sInf ((fun x ↦ (WithBot.some (f x) : EReal)) '' S)
  have hEq : _ = (t : EReal) ↔ IsGLB ((fun x ↦ (WithBot.some (f x) : EReal)) '' S) (t : EReal) :=
    ⟨fun h ↦ h ▸ hs, fun h ↦ hs.unique h⟩
  refine hEq.trans ((isGLB_iff_realCut Real.toEReal EReal.coe_strictMono hd).trans ?_)
  constructor
  · rintro ⟨hBound, hApproach⟩
    refine ⟨fun y hy hlt ↦ hBound _ ⟨y, hy, rfl⟩ (WithBot.coe_lt_coe.mpr hlt), ?_⟩
    intro b hb
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := hApproach b hb
    exact ⟨y, hy, WithBot.coe_lt_coe.mp hlt⟩
  · rintro ⟨hBound, hApproach⟩
    constructor
    · rintro _ ⟨y, hy, rfl⟩ hlt
      exact hBound y hy (WithBot.coe_lt_coe.mp hlt)
    · intro b hb
      obtain ⟨y, hy, hlt⟩ := hApproach b hb
      exact ⟨_, ⟨y, hy, rfl⟩, WithBot.coe_lt_coe.mpr hlt⟩

/-- The finite graph of the parameterized supremum is semialgebraic.
The supremum is taken in `EReal`, including for an empty parameter set. -/
theorem Function.isSemialgebraic_sSupGraph {ι : Type u} {κ : Type v} [Finite ι] [Finite κ]
    (objective : (Sum ι κ → ℝ) → WithTop ℝ) (params : Set (κ → ℝ))
    (hObjective : Function.isSemialgebraic objective) (hParams : params.isSemialgebraic) :
    Set.isSemialgebraic {point : Option ι → ℝ |
      sSup ((fun param ↦ (WithBot.some (objective (Sum.elim (point ∘ some) param)) : EReal))
        '' params) = (point none : EReal)} := by
  -- The upper-cut formula checks the bound and witnesses below it.
  refine (semialgebraicExtremumCut objective hObjective hParams true).congr ?_
  intro x
  exact (ereal_sSup_eq_coe_iff (fun y ↦ objective (Sum.elim (x ∘ some) y)) params (x none)).symm

/-- The finite graph of the parameterized infimum is semialgebraic.
The infimum is taken in `EReal`, including for fibers unbounded below. -/
theorem Function.isSemialgebraic_sInfGraph {ι : Type u} {κ : Type v} [Finite ι] [Finite κ]
    (objective : (Sum ι κ → ℝ) → WithTop ℝ) (params : Set (κ → ℝ))
    (hObjective : Function.isSemialgebraic objective) (hParams : params.isSemialgebraic) :
    Set.isSemialgebraic {point : Option ι → ℝ |
      sInf ((fun param ↦ (WithBot.some (objective (Sum.elim (point ∘ some) param)) : EReal))
        '' params) = (point none : EReal)} := by
  -- The lower-cut formula checks the bound and witnesses above it.
  refine (semialgebraicExtremumCut objective hObjective hParams false).congr ?_
  intro x
  exact (ereal_sInf_eq_coe_iff (fun y ↦ objective (Sum.elim (x ∘ some) y)) params (x none)).symm

/-- For a nonempty parameter set, the semialgebraic supremum can be taken in `WithTop ℝ`. -/
theorem Function.isSemialgebraic_sSup {ι : Type u} {κ : Type v} [Finite ι] [Finite κ]
    (objective : (Sum ι κ → ℝ) → WithTop ℝ) (params : Set (κ → ℝ))
    (hObjective : Function.isSemialgebraic objective) (hParams : params.isSemialgebraic)
    (hNonempty : params.Nonempty) :
    Function.isSemialgebraic (fun point ↦
      sSup ((fun param ↦ objective (Sum.elim point param)) '' params)) := by
  apply Function.isSemialgebraic_iff.mpr
  -- A nonempty fiber has a least upper bound in `WithTop ℝ`; use its real cuts.
  refine (semialgebraicExtremumCut objective hObjective hParams true).congr ?_
  intro point
  let f (y : κ → ℝ) := objective (Sum.elim (point ∘ some) y)
  have hs := WithTop.isLUB_sSup' (hNonempty.image f)
  rw [Function.mem_finiteGraph]
  have hEq : sSup (f '' params) = (point none : WithTop ℝ) ↔
      IsLUB (f '' params) (point none : WithTop ℝ) :=
    ⟨fun h ↦ h ▸ hs, fun h ↦ hs.unique h⟩
  change _ ↔ sSup (f '' params) = (point none : WithTop ℝ)
  rw [hEq]
  have hd : ∀ z : WithTop ℝ, z < (point none : WithTop ℝ) →
      ∃ b : ℝ, b < point none ∧ z ≤ (b : WithTop ℝ) := by
    intro z hz
    cases z using WithTop.recTopCoe with
    | top => exact (not_lt_of_ge le_top hz).elim
    | coe b => exact ⟨b, WithTop.coe_lt_coe.mp hz, le_rfl⟩
  simpa only [Set.mem_ofPred_eq, Set.forall_mem_image, Set.exists_mem_image, ↓reduceIte, f] using
    (isLUB_iff_realCut WithTop.some WithTop.coe_strictMono (S := f '' params) hd).symm

/-- For pointwise bounded-below objective values, the semialgebraic infimum can be taken in
`WithTop ℝ`. An empty fiber has infimum `⊤`. -/
theorem Function.isSemialgebraic_sInf {ι : Type u} {κ : Type v} [Finite ι] [Finite κ]
    (objective : (Sum ι κ → ℝ) → WithTop ℝ) (params : Set (κ → ℝ))
    (hObjective : Function.isSemialgebraic objective) (hParams : params.isSemialgebraic)
    (hBddBelow : ∀ point, BddBelow ((fun param ↦ objective (Sum.elim point param)) '' params)) :
    Function.isSemialgebraic (fun point ↦
      sInf ((fun param ↦ objective (Sum.elim point param)) '' params)) := by
  apply Function.isSemialgebraic_iff.mpr
  -- The bounded-below hypothesis supplies the greatest lower bound in `WithTop ℝ`.
  refine (semialgebraicExtremumCut objective hObjective hParams false).congr ?_
  intro point
  let f (y : κ → ℝ) := objective (Sum.elim (point ∘ some) y)
  have hs := WithTop.isGLB_sInf' (hBddBelow (point ∘ some))
  rw [Function.mem_finiteGraph]
  have hEq : sInf (f '' params) = (point none : WithTop ℝ) ↔
      IsGLB (f '' params) (point none : WithTop ℝ) :=
    ⟨fun h ↦ h ▸ hs, fun h ↦ hs.unique h⟩
  change _ ↔ sInf (f '' params) = (point none : WithTop ℝ)
  rw [hEq]
  have hd : ∀ z : WithTop ℝ, (point none : WithTop ℝ) < z →
      ∃ b : ℝ, point none < b ∧ (b : WithTop ℝ) ≤ z := by
    intro z hz
    cases z using WithTop.recTopCoe with
    | top => exact ⟨point none + 1, lt_add_of_pos_right _ zero_lt_one, le_top⟩
    | coe b => exact ⟨b, WithTop.coe_lt_coe.mp hz, le_rfl⟩
  simpa only [Set.mem_ofPred_eq, Set.forall_mem_image, Set.exists_mem_image,
    Bool.false_eq_true, ↓reduceIte, f] using
    (isGLB_iff_realCut WithTop.some WithTop.coe_strictMono (S := f '' params) hd).symm

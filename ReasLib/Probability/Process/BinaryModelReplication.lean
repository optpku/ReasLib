/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.BinaryModel
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Algebra.BigOperators.Fin
import ReasLib.MeasureTheory.MeasurableSpace.FactorsThrough
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Payoff replication in a binary model

Every real payoff measurable with respect to the terminal price filtration of
a finite binary model is the sum of a deterministic initial capital and
trading gains from a bounded predictable strategy. Backward induction solves
the two repayment equations at each history and uses terminal measurability
to handle branches with the same price.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 9.
-/

public section

open MeasureTheory
open scoped MeasureTheory BigOperators

universe u

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]
variable {T : ℕ} {X : Fin (T + 1) → Ω → ℝ}

/-- The current price is recovered from the positive-time history, using the
deterministic initial value when the history is empty. -/
private def currentPriceFromHistory (x0 : ℝ) : ∀ n : ℕ, (Fin n → ℝ) → ℝ
  | 0, _ => x0
  | n + 1, hist => hist (Fin.last n)

/-- The current price extracted from an empty history is the initial
value. -/
@[simp] private lemma currentPriceFromHistory_zero (x0 : ℝ) :
    currentPriceFromHistory x0 0 = fun _ ↦ x0 := rfl

/-- For a nonempty history, the current price is its last entry. -/
@[simp] private lemma currentPriceFromHistory_succ (x0 : ℝ) (n : ℕ) (hist : Fin (n + 1) → ℝ) :
    currentPriceFromHistory x0 (n + 1) hist = hist (Fin.last n) := rfl

omit [MeasurableSpace Ω] in
/-- The current price can be read off from the corresponding positive-time
price history. -/
private lemma currentPriceFromHistory_priceHistory
    {x0 : ℝ} (hX0 : X 0 = fun _ ↦ x0) :
    ∀ n : ℕ, (hn : n ≤ T) →
      (fun ω ↦ currentPriceFromHistory x0 n (priceHistory (X := X) n hn ω)) =
        X ⟨n, lt_of_le_of_lt hn (Nat.lt_succ_self T)⟩
  | 0, _ => by
      funext ω
      simpa [currentPriceFromHistory] using (congrFun hX0 ω).symm
  | n + 1, hn => by
      funext ω
      simp [currentPriceFromHistory, priceHistory]

/-- A real-valued function with finite range is bounded. -/
private lemma bounded_of_factorsThrough_finite {α β : Type*} [Finite β] {g : α → β} {u : α → ℝ}
    (hu : u.FactorsThrough g) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a, |u a| ≤ R := by
  obtain ⟨e, rfl⟩ := (Function.factorsThrough_iff u).1 hu
  obtain ⟨B, hB⟩ := (Set.finite_range fun b ↦ |e b|).bddAbove
  exact ⟨max B 0, le_max_right B 0,
    fun a ↦ (hB ⟨g a, rfl⟩).trans (le_max_left B 0)⟩

/-- The quotient stake solves both branch equations when the prices differ. When the
branch prices and values coincide, a zero stake solves both equations. -/
private lemma solveTwoBranchLinearSystem
    {xPrev xMinus xPlus vMinus vPlus : ℝ}
    (hCompat : xMinus = xPlus → vMinus = vPlus) :
    let stake := if xPlus = xMinus then 0 else (vPlus - vMinus) / (xPlus - xMinus)
    let vPrev := vPlus - stake * (xPlus - xPrev)
    vPrev + stake * (xMinus - xPrev) = vMinus ∧
      vPrev + stake * (xPlus - xPrev) = vPlus := by
  classical
  by_cases hEq : xPlus = xMinus
  · subst hEq
    simp [hCompat rfl]
  · have hx : xPlus - xMinus ≠ 0 := sub_ne_zero.mpr hEq
    simp [hEq]
    field_simp [hx]
    ring

omit [MeasurableSpace Ω] in
/-- A real-valued function that factors through the empty history is
constant. -/
private lemma factorsThrough_emptyHistory_eq_const
    {α : Type*} {u : Ω → ℝ} {h : Ω → Fin 0 → α} (hu : u.FactorsThrough h) :
    ∃ c : ℝ, u = fun _ ↦ c := by
  classical
  rcases (Function.factorsThrough_iff u).1 hu with ⟨e, rfl⟩
  refine ⟨e (fun i ↦ nomatch i), ?_⟩
  funext ω
  have : h ω = (fun i ↦ nomatch i) := by
    funext i
    exact nomatch i
  simp [this]

/-- The generated filtration of the truncated process agrees with the
original generated filtration on the earlier times. -/
private lemma generatedFiltration_castSucc
    {n : ℕ} {Y : Fin (n + 2) → Ω → ℝ} (hY : IsStochasticProcess Y) (i : Fin (n + 1)) :
    generatedFiltration (fun j : Fin (n + 1) ↦ Y j.castSucc) (fun j ↦ hY j.castSucc) i =
      generatedFiltration Y hY i.castSucc := by
  change generatedFiltrationSpace (fun j : Fin (n + 1) ↦ Y j.castSucc) i =
    generatedFiltrationSpace Y i.castSucc
  apply le_antisymm
  · refine iSup₂_le fun j hj ↦ ?_
    refine le_iSup_of_le j.castSucc ?_
    refine le_iSup_of_le (Fin.castSucc_le_castSucc_iff.mpr hj) le_rfl
  · refine iSup₂_le fun j hj ↦ ?_
    have hj_last : j ≠ Fin.last (n + 1) := by
      exact Fin.ne_of_lt (lt_of_le_of_lt hj i.castSucc_lt_last)
    obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last hj_last
    refine le_iSup_of_le k ?_
    refine le_iSup_of_le (Fin.castSucc_le_castSucc_iff.mp hj) le_rfl

/-- On the finite time set `Fin (T + 1)`, predictability follows from
measurability of the time-`0` slice and of each successor slice with respect to the previous
σ-algebra. -/
private lemma isPredictable_of_measurableSuccFin (hBinary : IsBinaryModel X)
    {H : Fin (T + 1) → Ω → ℝ}
    (h0 : Measurable[generatedFiltration X hBinary.isStochasticProcess 0] (H 0))
    (hsucc : ∀ i : Fin T,
      Measurable[generatedFiltration X hBinary.isStochasticProcess i.castSucc] (H i.succ)) :
    IsStronglyPredictable (generatedFiltration X hBinary.isStochasticProcess) H := by
  refine Measurable.stronglyMeasurable ?_
  intro s hs
  have hsplit :
      Function.uncurry H ⁻¹' s =
        ({(0 : Fin (T + 1))} ×ˢ (H 0 ⁻¹' s) ∪
          ⋃ i : Fin T, ({i.succ} : Set (Fin (T + 1))) ×ˢ (H i.succ ⁻¹' s)) := by
    ext p
    rcases p with ⟨i, ω⟩
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
    · simp [Set.mem_iUnion]
      intro x hx _
      exact (Fin.succ_ne_zero x hx.symm).elim
    · simp [Set.mem_iUnion]
  rw [hsplit]
  refine (measurableSet_predictable_singleton_bot_prod (h0 hs)).union ?_
  refine MeasurableSet.iUnion fun i ↦ ?_
  have hsingleton : ({i.succ} : Set (Fin (T + 1))) = Set.Ioc i.castSucc i.succ := by
    ext j
    constructor
    · intro hj
      subst hj
      exact ⟨Fin.castSucc_lt_succ, le_rfl⟩
    · intro hj
      have hjne : j ≠ 0 := by
        intro hzero
        have : ¬ i.castSucc < (0 : Fin (T + 1)) := not_lt_of_ge (Fin.zero_le _)
        exact this (hzero ▸ hj.1)
      obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hjne
      have hki : k ≤ i := by
        simpa using hj.2
      have hik : i ≤ k := by
        simpa using hj.1
      have hk : k = i := le_antisymm hki hik
      simp [hk]
  rw [hsingleton]
  -- After normalizing the singleton as an interval slice, the standard predictable generator
  -- applies directly.
  exact measurableSet_predictable_Ioc_prod i.castSucc i.succ (hsucc i hs)

/-- At the terminal time of a finite binary model, a terminal-measurable
payoff can be written as a previous-time continuation value plus a bounded last stake times the
last increment. -/
private lemma backwardStep_replication_terminal
    {n : ℕ} {Y : Fin (n + 2) → Ω → ℝ} (hY : IsBinaryModel Y) {V : Ω → ℝ}
    (hV : Measurable[generatedFiltration Y hY.isStochasticProcess (Fin.last (n + 1))] V) :
    ∃ Vprev Hlast : Ω → ℝ,
      Measurable[generatedFiltration Y hY.isStochasticProcess (Fin.castSucc (Fin.last n))] Vprev ∧
      Measurable[generatedFiltration Y hY.isStochasticProcess (Fin.castSucc (Fin.last n))] Hlast ∧
      (∃ R : ℝ, 0 ≤ R ∧ ∀ ω, |Hlast ω| ≤ R) ∧
      V = fun ω ↦
        Vprev ω +
          Hlast ω * (Y (Fin.last (n + 1)) ω - Y (Fin.castSucc (Fin.last n)) ω) := by
  classical
  obtain ⟨x0, hY0, D, hD, f, hStep⟩ := IsBinaryModel.exists_representation hY
  let prevHistory : Ω → Fin n → ℝ :=
    priceHistory (X := Y) n (Nat.le_of_lt (Nat.lt_succ_self n))
  let terminalHistory : Ω → Fin (n + 1) → ℝ :=
    priceHistory (X := Y) (n + 1) (Nat.le_refl _)
  let nFin : Fin (n + 1) := Fin.last n
  have hVterminal :
      Measurable[MeasurableSpace.comap terminalHistory inferInstance] V :=
    (show Measurable[generatedFiltration Y hY.isStochasticProcess (Fin.last (n + 1))] V from hV).mono
      (generatedFiltration_le_comap_priceHistory (X := Y) hY (n + 1) (Nat.le_refl _)) le_rfl
  have hfactor : V.FactorsThrough terminalHistory := hVterminal.factorsThrough
  rcases (Function.factorsThrough_iff V).1 hfactor with ⟨g, hg⟩
  let xPrevFn : (Fin n → ℝ) → ℝ := currentPriceFromHistory x0 n
  let xMinus : (Fin n → ℝ) → ℝ := fun hist ↦ f nFin hist ⟨-1, Or.inl rfl⟩
  let xPlus : (Fin n → ℝ) → ℝ := fun hist ↦ f nFin hist ⟨1, Or.inr rfl⟩
  let vMinus : (Fin n → ℝ) → ℝ := fun hist ↦ g (Fin.snoc hist (xMinus hist))
  let vPlus : (Fin n → ℝ) → ℝ := fun hist ↦ g (Fin.snoc hist (xPlus hist))
  have hCompat : ∀ hist, xMinus hist = xPlus hist → vMinus hist = vPlus hist := by
    intro hist hEq
    dsimp [vMinus, vPlus]
    congr 1
    ext i
    obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
    · simp
    · simpa [xMinus, xPlus] using hEq
  let stakeFn : (Fin n → ℝ) → ℝ := fun hist ↦
    if xPlus hist = xMinus hist then
      0
    else
      (vPlus hist - vMinus hist) / (xPlus hist - xMinus hist)
  let prevFn : (Fin n → ℝ) → ℝ := fun hist ↦
    vPlus hist - stakeFn hist * (xPlus hist - xPrevFn hist)
  have hSolve : ∀ hist,
      prevFn hist + stakeFn hist * (xMinus hist - xPrevFn hist) = vMinus hist ∧
        prevFn hist + stakeFn hist * (xPlus hist - xPrevFn hist) = vPlus hist := by
    intro hist
    simpa [prevFn, stakeFn, xPrevFn, xMinus, xPlus, vMinus, vPlus] using
      (solveTwoBranchLinearSystem
        (xPrev := xPrevFn hist) (xMinus := xMinus hist) (xPlus := xPlus hist)
        (vMinus := vMinus hist) (vPlus := vPlus hist) (hCompat hist))
  let Vprev : Ω → ℝ := fun ω ↦ prevFn (prevHistory ω)
  let Hlast : Ω → ℝ := fun ω ↦ stakeFn (prevHistory ω)
  have hPrevFactor : Vprev.FactorsThrough prevHistory := by
    rw [Function.factorsThrough_iff]
    exact ⟨prevFn, rfl⟩
  have hLastFactor : Hlast.FactorsThrough prevHistory := by
    rw [Function.factorsThrough_iff]
    exact ⟨stakeFn, rfl⟩
  have hPrevHistoryFinite : (Set.range prevHistory).Finite :=
    priceHistory_range_finite (X := Y) hY n (Nat.le_of_lt (Nat.lt_succ_self n))
  have hPrevHistoryMeas :
      Measurable[generatedFiltration Y hY.isStochasticProcess (Fin.castSucc (Fin.last n))]
        prevHistory :=
    priceHistory_measurable (X := Y) hY n (Nat.le_of_lt (Nat.lt_succ_self n))
  have hPrevComapLe :
      MeasurableSpace.comap prevHistory inferInstance ≤
        generatedFiltration Y hY.isStochasticProcess (Fin.castSucc (Fin.last n)) :=
    (measurable_iff_comap_le).mp hPrevHistoryMeas
  have hVprevMeas :
      Measurable[generatedFiltration Y hY.isStochasticProcess (Fin.castSucc (Fin.last n))] Vprev :=
    (Measurable.of_factorsThrough_of_finiteRange hPrevFactor hPrevHistoryFinite).mono hPrevComapLe
      le_rfl
  have hHlastMeas :
      Measurable[generatedFiltration Y hY.isStochasticProcess (Fin.castSucc (Fin.last n))] Hlast :=
    (Measurable.of_factorsThrough_of_finiteRange hLastFactor hPrevHistoryFinite).mono hPrevComapLe
      le_rfl
  let prevHistoryRange : Ω → Set.range prevHistory := fun ω ↦ ⟨prevHistory ω, ⟨ω, rfl⟩⟩
  have hLastRangeFactor : Hlast.FactorsThrough prevHistoryRange := by
    rw [Function.factorsThrough_iff]
    exact ⟨fun z ↦ stakeFn z.1, rfl⟩
  have hHlastBound :
      ∃ R : ℝ, 0 ≤ R ∧ ∀ ω, |Hlast ω| ≤ R := by
    exact @bounded_of_factorsThrough_finite _ _ hPrevHistoryFinite.to_subtype _ _
      hLastRangeFactor
  refine ⟨Vprev, Hlast, hVprevMeas, hHlastMeas, hHlastBound, ?_⟩
  -- Evaluate the deterministic branch solver on the realized prefix history and the realized
  -- terminal branch.
  funext ω
  let hist := prevHistory ω
  have hPrevPrice :
      xPrevFn hist = Y (Fin.castSucc (Fin.last n)) ω := by
    exact congrFun (currentPriceFromHistory_priceHistory (X := Y) hY0 n
      (Nat.le_of_lt (Nat.lt_succ_self n))) ω
  have hLastStep :
      Y (Fin.last (n + 1)) ω = f nFin hist (D nFin ω) := by
    exact congrFun (binaryStep_eq_priceHistory (X := Y) hY0 hStep n (Nat.lt_succ_self n)) ω
  have hLastIndex :
      (⟨n + 1, Nat.succ_lt_succ (Nat.lt_succ_self n)⟩ : Fin (n + 2)) = Fin.last (n + 1) := by
    ext
    rfl
  have hTerminalHistory :
      terminalHistory ω = Fin.snoc hist (Y (Fin.last (n + 1)) ω) := by
    ext i
    obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
    · simp [terminalHistory, prevHistory, hist]
    · simp [terminalHistory, hLastIndex]
  have hVvalue :
      V ω = g (Fin.snoc hist (Y (Fin.last (n + 1)) ω)) := by
    simpa [Function.comp, hTerminalHistory] using congrFun hg ω
  rcases (D nFin ω).property with hMinus | hPlus
  · have hBranch :
        D nFin ω = ⟨-1, Or.inl rfl⟩ := by
      apply Subtype.ext
      simpa using hMinus
    have hLastValue : Y (Fin.last (n + 1)) ω = xMinus hist := by
      simpa [xMinus, hist, hBranch] using hLastStep
    have hVminus : V ω = vMinus hist := by
      calc
        V ω = g (Fin.snoc hist (Y (Fin.last (n + 1)) ω)) := hVvalue
        _ = g (Fin.snoc hist (xMinus hist)) := by rw [hLastValue]
        _ = vMinus hist := by simp [vMinus]
    calc
      V ω = vMinus hist := hVminus
      _ = prevFn hist + stakeFn hist * (xMinus hist - xPrevFn hist) := by
        symm
        exact (hSolve hist).1
      _ = Vprev ω +
            Hlast ω * (Y (Fin.last (n + 1)) ω - Y (Fin.castSucc (Fin.last n)) ω) := by
        simp [Vprev, Hlast, hist, hLastValue, hPrevPrice]
  · have hBranch :
        D nFin ω = ⟨1, Or.inr rfl⟩ := by
      apply Subtype.ext
      simpa using hPlus
    have hLastValue : Y (Fin.last (n + 1)) ω = xPlus hist := by
      simpa [xPlus, hist, hBranch] using hLastStep
    have hVplus : V ω = vPlus hist := by
      calc
        V ω = g (Fin.snoc hist (Y (Fin.last (n + 1)) ω)) := hVvalue
        _ = g (Fin.snoc hist (xPlus hist)) := by rw [hLastValue]
        _ = vPlus hist := by simp [vPlus]
    calc
      V ω = vPlus hist := hVplus
      _ = prevFn hist + stakeFn hist * (xPlus hist - xPrevFn hist) := by
        symm
        exact (hSolve hist).2
      _ = Vprev ω +
            Hlast ω * (Y (Fin.last (n + 1)) ω - Y (Fin.castSucc (Fin.last n)) ω) := by
        simp [Vprev, Hlast, hist, hLastValue, hPrevPrice]

omit [MeasurableSpace Ω] in
/-- Extending a truncated hedge by `Fin.lastCases` splits the full gain
sum into the truncated gain and the terminal increment term. -/
private lemma gainSum_finLastCases
    {n : ℕ} {Y : Fin (n + 2) → Ω → ℝ}
    {Htrunc : Fin (n + 1) → Ω → ℝ} {Hlast : Ω → ℝ} :
    (fun ω ↦
      ∑ k : Fin (n + 1),
        Fin.lastCases (Hlast ω) (fun j ↦ Htrunc j ω) k.succ *
          (Y k.succ ω - Y k.castSucc ω)) =
      fun ω ↦
        (∑ k : Fin n,
          Htrunc k.succ ω *
            ((fun i : Fin (n + 1) ↦ Y i.castSucc) k.succ ω -
              (fun i : Fin (n + 1) ↦ Y i.castSucc) k.castSucc ω)) +
          Hlast ω * (Y (Fin.last (n + 1)) ω - Y (Fin.castSucc (Fin.last n)) ω) := by
  funext ω
  rw [Fin.sum_univ_castSucc, Fin.succ_last, Fin.lastCases_last]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Fin.castSucc_succ, Fin.lastCases_castSucc]

/-- At horizon `0`, filtration measurability means the payoff is
constant. -/
private lemma binaryModelRepresentationBase
    {Y : Fin 1 → Ω → ℝ} (hY : IsBinaryModel Y) {V : Ω → ℝ}
    (hV : Measurable[generatedFiltration Y hY.isStochasticProcess 0] V) :
    ∃ c : ℝ, V = fun _ ↦ c := by
  have hVhist :
      Measurable[MeasurableSpace.comap (priceHistory (X := Y) 0 (Nat.zero_le 0)) inferInstance] V :=
    hV.mono
      (generatedFiltration_le_comap_priceHistory (X := Y) hY 0 (Nat.zero_le 0)) le_rfl
  have hfactor :
      V.FactorsThrough (priceHistory (X := Y) 0 (Nat.zero_le 0)) :=
    hVhist.factorsThrough
  -- The length-`0` history has only one value, so every factor through it is constant.
  exact factorsThrough_emptyHistory_eq_const hfactor

/-- A terminal-measurable payoff in a finite binary model admits a
representation by an initial capital and a bounded strategy with measurable successor slices. -/
private lemma binaryModelRepresentationAux
    {n : ℕ} {Y : Fin (n + 1) → Ω → ℝ} (hY : IsBinaryModel Y) {V : Ω → ℝ}
    (hV : Measurable[generatedFiltration Y hY.isStochasticProcess (Fin.last n)] V) :
    ∃ H : Fin (n + 1) → Ω → ℝ, ∃ c : ℝ,
      H 0 = 0 ∧
      (∀ i : Fin n,
        Measurable[generatedFiltration Y hY.isStochasticProcess i.castSucc] (H i.succ)) ∧
      (∀ i : Fin (n + 1), ∃ R : ℝ, 0 ≤ R ∧ ∀ ω, |H i ω| ≤ R) ∧
      V = fun ω ↦ c + ∑ k : Fin n, H k.succ ω * (Y k.succ ω - Y k.castSucc ω) := by
  classical
  induction n generalizing V with
  | zero =>
      rcases binaryModelRepresentationBase (Y := Y) hY hV with ⟨c, hconst⟩
      refine ⟨fun _ _ ↦ 0, c, rfl, ?_, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        refine ⟨0, le_rfl, ?_⟩
        intro ω
        simp
      · funext ω
        simp [hconst]
  | succ n ih =>
      rcases backwardStep_replication_terminal (Y := Y) hY hV with
        ⟨Vprev, Hlast, hVprevMeas, hHlastMeas, hHlastBound, hStepRep⟩
      let Ytrunc : Fin (n + 1) → Ω → ℝ := fun i ↦ Y i.castSucc
      have hYtrunc : IsBinaryModel Ytrunc :=
        hY.castSucc
      have hYtruncProcess :
          hYtrunc.isStochasticProcess = (fun i : Fin (n + 1) ↦ hY.isStochasticProcess i.castSucc) := by
        funext i
        exact Subsingleton.elim _ _
      have hVprevTrunc :
          Measurable[generatedFiltration Ytrunc hYtrunc.isStochasticProcess (Fin.last n)] Vprev := by
        have hVprevExplicit :
            Measurable[generatedFiltration (fun i : Fin (n + 1) ↦ Y i.castSucc)
              (fun i : Fin (n + 1) ↦ hY.isStochasticProcess i.castSucc) (Fin.last n)] Vprev := by
          rw [generatedFiltration_castSucc (Y := Y) hY.isStochasticProcess (Fin.last n)]
          exact hVprevMeas
        simpa [hYtruncProcess] using hVprevExplicit
      rcases ih (Y := Ytrunc) hYtrunc hVprevTrunc with
        ⟨Htrunc, c, hHtrunc0, hHtruncsucc, hHtruncBound, hRepPrev⟩
      let H : Fin (n + 2) → Ω → ℝ := fun j ω ↦
        Fin.lastCases (Hlast ω) (fun k ↦ Htrunc k ω) j
      refine ⟨H, c, ?_, ?_, ?_, ?_⟩
      · -- The extended hedge inherits the zero initial position from the truncated hedge.
        funext ω
        have hZeroValue : H 0 ω = Htrunc 0 ω := by
          change Fin.lastCases (Hlast ω) (fun k ↦ Htrunc k ω) (0 : Fin (n + 1)).castSucc =
            Htrunc 0 ω
          rw [Fin.lastCases_castSucc]
        rw [hZeroValue]
        exact congrFun hHtrunc0 ω
      · intro i
        obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
        · -- Earlier successor slices come from the induction hypothesis on the truncated model.
          have hSlice :
              Measurable[generatedFiltration Y hY.isStochasticProcess (j.castSucc).castSucc]
                (Htrunc j.succ) := by
            rw [← generatedFiltration_castSucc (Y := Y) hY.isStochasticProcess j.castSucc]
            have hSliceExplicit :
                Measurable[generatedFiltration (fun i : Fin (n + 1) ↦ Y i.castSucc)
                  (fun i : Fin (n + 1) ↦ hY.isStochasticProcess i.castSucc) j.castSucc]
                  (Htrunc j.succ) := by
              simpa [hYtruncProcess] using hHtruncsucc j
            exact hSliceExplicit
          have hIndex : j.castSucc.succ = (j.succ).castSucc := by
            ext
            rfl
          have hHeq : H j.castSucc.succ = Htrunc j.succ := by
            funext ω
            rw [hIndex]
            change Fin.lastCases (Hlast ω) (fun k ↦ Htrunc k ω) (j.succ).castSucc = Htrunc j.succ ω
            rw [Fin.lastCases_castSucc]
          rw [hHeq]
          exact hSlice
        · -- The terminal successor slice is exactly the last-step hedge.
          simpa [H] using hHlastMeas
      · intro i
        obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
        · -- Bounds on earlier slices are inherited from the truncated hedge.
          simpa [H] using hHtruncBound j
        · -- The terminal slice uses the bound supplied by the backward step.
          simpa [H] using hHlastBound
      · -- Assemble the truncated representation with the final one-step replication identity.
        funext ω
        have hGain :=
          congrFun (gainSum_finLastCases (Y := Y) (Htrunc := Htrunc) (Hlast := Hlast)) ω
        calc
          V ω =
              Vprev ω +
                Hlast ω * (Y (Fin.last (n + 1)) ω - Y (Fin.castSucc (Fin.last n)) ω) := by
            simpa using congrFun hStepRep ω
          _ =
              (c + ∑ k : Fin n,
                Htrunc k.succ ω * (Ytrunc k.succ ω - Ytrunc k.castSucc ω)) +
                Hlast ω * (Y (Fin.last (n + 1)) ω - Y (Fin.castSucc (Fin.last n)) ω) := by
            rw [congrFun hRepPrev ω]
          _ =
              c +
                ((∑ k : Fin n,
                  Htrunc k.succ ω * (Ytrunc k.succ ω - Ytrunc k.castSucc ω)) +
                  Hlast ω * (Y (Fin.last (n + 1)) ω - Y (Fin.castSucc (Fin.last n)) ω)) := by
            rw [add_assoc]
          _ =
              c + ∑ k : Fin (n + 1), H k.succ ω * (Y k.succ ω - Y k.castSucc ω) := by
            rw [← hGain]

-- Backward induction solves the two branch equations at each step, producing a predictable stake
-- and a continuation value measurable at the preceding time.
/-- In a binary model, every terminal payoff measurable with respect to the terminal
generated filtration is replicated by an initial capital and a bounded predictable strategy whose
finite gain sum matches the terminal payoff at time `T`. -/
theorem IsBinaryModel.exists_predictable_replication (hBinary : IsBinaryModel X) {V_T : Ω → ℝ}
    (hV_T : Measurable[generatedFiltration X hBinary.isStochasticProcess (Fin.last T)] V_T) :
    ∃ H : Fin (T + 1) → Ω → ℝ,
      IsStronglyPredictable (generatedFiltration X hBinary.isStochasticProcess) H ∧
        (∀ n : Fin (T + 1), ∃ R : ℝ, 0 ≤ R ∧ ∀ ω, |H n ω| ≤ R) ∧
        ∃ initialCapital : ℝ,
          V_T = fun ω ↦ initialCapital +
            ∑ k : Fin T, H k.succ ω * (X k.succ ω - X k.castSucc ω) := by
  classical
  rcases binaryModelRepresentationAux (Y := X) hBinary hV_T with
    ⟨H, initialCapital, hH0, hHsucc, hHbounded, hrepr⟩
  have hHpredictable : IsStronglyPredictable (generatedFiltration X hBinary.isStochasticProcess) H := by
    have hHmeas0 : Measurable[generatedFiltration X hBinary.isStochasticProcess 0] (H 0) := by
      -- The auxiliary theorem fixes the initial slice to zero, so time-`0`
      -- measurability is immediate.
      rw [hH0]
      exact measurable_const
    exact isPredictable_of_measurableSuccFin hBinary hHmeas0 hHsucc
  -- Package the predictable strategy, the slice bounds, and the gain representation.
  exact ⟨H, hHpredictable, hHbounded, ⟨initialCapital, hrepr⟩⟩

end ProbabilityTheory

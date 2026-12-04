/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Probability.Process.Basic
public import ReasLib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Binary stochastic processes

A finite binary model starts at a deterministic value and updates by applying
a deterministic function to its past values and a measurable sign-valued
innovation. A finite price history can be reconstructed from the innovation
history and therefore takes only finitely many values. For processes whose
finite truncations are binary models, the module defines the natural
filtration and the associated canonical limit variable.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 9 and 22.
-/

public section

open MeasureTheory
open scoped MeasureTheory

universe u

namespace ProbabilityTheory

variable {Ω : Type u}

/-- The positive-time history `(X₁(ω), …, Xₙ(ω))` preceding time `n + 1`. -/
@[expose]
def binaryModelHistory {T : ℕ} (X : Fin (T + 1) → Ω → ℝ) (n : Fin T) (ω : Ω) :
    Fin n.1 → ℝ :=
  fun i ↦ X ⟨i.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt i.2) (Nat.lt_succ_of_lt n.2)⟩ ω

/-- The `i`th entry of the history before time `n + 1` is the process value at time `i + 1`. -/
@[simp] theorem binaryModelHistory_apply {T : ℕ} (X : Fin (T + 1) → Ω → ℝ) (n : Fin T) (ω : Ω)
    (i : Fin n.1) :
    binaryModelHistory X n ω i =
      X ⟨i.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt i.2) (Nat.lt_succ_of_lt n.2)⟩ ω := rfl

variable [MeasurableSpace Ω]

/-- A finite real-valued stochastic process is a binary model if it starts at a deterministic
value and its value at time `n + 1` is a deterministic function of `X₁, …, Xₙ` and a measurable
`{-1,1}`-valued innovation at that time. -/
@[expose]
def IsBinaryModel {T : ℕ} (X : Fin (T + 1) → Ω → ℝ) : Prop :=
  IsStochasticProcess X ∧
    ∃ x0 : ℝ,
      X 0 = (fun _ ↦ x0) ∧
        ∃ D : Fin T → Ω → {x : ℝ // x = -1 ∨ x = 1},
          (∀ n, Measurable (D n)) ∧
            ∃ f : ∀ n : Fin T, (Fin n.1 → ℝ) → {x : ℝ // x = -1 ∨ x = 1} → ℝ,
              ∀ n : Fin T,
                X ⟨n.1 + 1, Nat.succ_lt_succ n.2⟩ =
                  fun ω ↦ f n (binaryModelHistory X n ω) (D n ω)

namespace IsBinaryModel

variable {T : ℕ} {X : Fin (T + 1) → Ω → ℝ}

/-- Every binary model is, in particular, a stochastic process. -/
theorem isStochasticProcess (hX : IsBinaryModel X) : IsStochasticProcess X :=
  hX.1

/-- A binary model has a deterministic initial value, measurable `{-1,1}`-valued innovations,
and deterministic update maps realizing each time `n + 1` from the previous positive-time
history and the innovation at that time. -/
theorem exists_representation (hX : IsBinaryModel X) :
    ∃ x0 : ℝ,
      X 0 = (fun _ ↦ x0) ∧
        ∃ D : Fin T → Ω → {x : ℝ // x = -1 ∨ x = 1},
          (∀ n, Measurable (D n)) ∧
            ∃ f : ∀ n : Fin T, (Fin n.1 → ℝ) → {x : ℝ // x = -1 ∨ x = 1} → ℝ,
              ∀ n : Fin T,
                X ⟨n.1 + 1, Nat.succ_lt_succ n.2⟩ =
                  fun ω ↦ f n (binaryModelHistory X n ω) (D n ω) :=
  hX.2

end IsBinaryModel

/-- If every finite truncation of a discrete real process is a binary model, then each time
marginal is strongly measurable. -/
theorem binaryModelTruncations_stronglyMeasurable {X : ℕ → Ω → ℝ}
    (hX_binary : ∀ T, IsBinaryModel (fun i : Fin (T + 1) ↦ X i.1)) :
    ∀ n, StronglyMeasurable (X n) := by
  intro n
  exact ((hX_binary n).isStochasticProcess ⟨n, Nat.lt_succ_self n⟩).stronglyMeasurable

section

variable {T : ℕ} {X : Fin (T + 1) → Ω → ℝ}

/-- The positive-time price history of length `n`, namely
`(X₁(ω), …, Xₙ(ω))`. -/
@[expose]
def priceHistory (n : ℕ) (hn : n ≤ T) : Ω → Fin n → ℝ :=
  fun ω i ↦ X ⟨i.1 + 1, lt_of_lt_of_le (Nat.succ_lt_succ i.2) (Nat.succ_le_succ hn)⟩ ω

/-- The innovation history of length `n`, namely
`(D₀(ω), …, Dₙ₋₁(ω))`. -/
@[expose]
def innovationHistory
    (D : Fin T → Ω → {x : ℝ // x = -1 ∨ x = 1}) (n : ℕ) (hn : n ≤ T) :
    Ω → Fin n → {x : ℝ // x = -1 ∨ x = 1} :=
  fun ω i ↦ D ⟨i.1, lt_of_lt_of_le i.2 hn⟩ ω

/-- Reconstruct the length-`n` price history from a deterministic
innovation history using the binary update maps. -/
@[expose]
def priceHistoryFromInnovation
    (x0 : ℝ)
    (f : ∀ n : Fin T, (Fin n.1 → ℝ) → {x : ℝ // x = -1 ∨ x = 1} → ℝ) :
    ∀ n : ℕ, n ≤ T → (Fin n → {x : ℝ // x = -1 ∨ x = 1}) → Fin n → ℝ
  | 0, _, _, i => nomatch i
  | n + 1, hn, z, i =>
      let hist := priceHistoryFromInnovation x0 f n (Nat.le_of_succ_le hn) (Fin.init z)
      (Fin.snoc hist
        (f ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) hn⟩ hist (z (Fin.last n))) : Fin (n + 1) → ℝ) i

/-- The `i`th price history coordinate is the price at time `i + 1`. -/
@[simp] lemma priceHistory_apply (n : ℕ) (hn : n ≤ T) (ω : Ω) (i : Fin n) :
    priceHistory (X := X) n hn ω i =
      X ⟨i.1 + 1, lt_of_lt_of_le (Nat.succ_lt_succ i.2) (Nat.succ_le_succ hn)⟩ ω := rfl

/-- The `i`th innovation history coordinate is the innovation at time `i`. -/
@[simp] lemma innovationHistory_apply
    (D : Fin T → Ω → {x : ℝ // x = -1 ∨ x = 1}) (n : ℕ) (hn : n ≤ T) (ω : Ω) (i : Fin n) :
    innovationHistory (T := T) D n hn ω i = D ⟨i.1, lt_of_lt_of_le i.2 hn⟩ ω := rfl

/-- The final entry of a reconstructed history is the update at its reconstructed prefix
and final innovation. -/
@[simp] lemma priceHistoryFromInnovation_last
    (x0 : ℝ)
    (f : ∀ n : Fin T, (Fin n.1 → ℝ) → {x : ℝ // x = -1 ∨ x = 1} → ℝ)
    (n : ℕ) (hn : n + 1 ≤ T) (z : Fin (n + 1) → {x : ℝ // x = -1 ∨ x = 1}) :
    priceHistoryFromInnovation (T := T) x0 f (n + 1) hn z (Fin.last n) =
      f ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) hn⟩
        (priceHistoryFromInnovation (T := T) x0 f n (Nat.le_of_succ_le hn) (Fin.init z))
        (z (Fin.last n)) := by
  simp [priceHistoryFromInnovation]

/-- The earlier entries of a reconstructed history agree with the reconstruction from
the innovation prefix. -/
@[simp] lemma priceHistoryFromInnovation_castSucc
    (x0 : ℝ)
    (f : ∀ n : Fin T, (Fin n.1 → ℝ) → {x : ℝ // x = -1 ∨ x = 1} → ℝ)
    (n : ℕ) (hn : n + 1 ≤ T) (z : Fin (n + 1) → {x : ℝ // x = -1 ∨ x = 1}) (i : Fin n) :
    priceHistoryFromInnovation (T := T) x0 f (n + 1) hn z i.castSucc =
      priceHistoryFromInnovation (T := T) x0 f n (Nat.le_of_succ_le hn) (Fin.init z) i := by
  simp [priceHistoryFromInnovation]

/-- The finite innovation history is measurable when each innovation
coordinate is measurable. -/
lemma innovationHistory_measurable
    {D : Fin T → Ω → {x : ℝ // x = -1 ∨ x = 1}}
    (hD : ∀ n, Measurable (D n)) (n : ℕ) (hn : n ≤ T) :
    Measurable (innovationHistory (T := T) D n hn) := by
  refine Measurable.of_eval ?_
  intro i
  simpa only [innovationHistory] using hD ⟨i.1, lt_of_lt_of_le i.2 hn⟩

/-- A function factoring through a finite-valued history map has finite
range. -/
private lemma finite_range_of_factorsThrough_finite
    {α β γ : Type*} [Finite β] [Nonempty γ] {f : α → β} {g : α → γ} (hg : g.FactorsThrough f) :
    (Set.range g).Finite := by
  classical
  rcases (Function.factorsThrough_iff g).1 hg with ⟨e, rfl⟩
  exact (Set.toFinite (Set.range e)).subset fun y hy ↦ by
    rcases hy with ⟨x, rfl⟩
    exact ⟨f x, rfl⟩

/-- The finite positive-time price history is measurable with respect to
the generated filtration at the same time. -/
lemma priceHistory_measurable (hBinary : IsBinaryModel X) (n : ℕ) (hn : n ≤ T) :
    Measurable[generatedFiltration X hBinary.isStochasticProcess
      ⟨n, lt_of_le_of_lt hn (Nat.lt_succ_self T)⟩] (priceHistory (X := X) n hn) := by
  change Measurable[generatedFiltrationSpace X
    ⟨n, lt_of_le_of_lt hn (Nat.lt_succ_self T)⟩] (priceHistory (X := X) n hn)
  rw [@measurable_pi_iff]
  intro i
  refine Measurable.of_comap_le ?_
  refine le_iSup_of_le ⟨i.1 + 1,
    lt_of_lt_of_le (Nat.succ_lt_succ i.2) (Nat.succ_le_succ hn)⟩ ?_
  exact le_iSup_of_le (Nat.succ_le_of_lt i.2) le_rfl

/-- Every coordinate up to time `n` is measurable with respect to the
length-`n` price history. -/
lemma generatedFiltration_le_comap_priceHistory (hBinary : IsBinaryModel X) (n : ℕ) (hn : n ≤ T) :
    generatedFiltration X hBinary.isStochasticProcess
      ⟨n, lt_of_le_of_lt hn (Nat.lt_succ_self T)⟩ ≤
      MeasurableSpace.comap (priceHistory (X := X) n hn) inferInstance := by
  obtain ⟨x0, hX0, -, -, -, -⟩ := IsBinaryModel.exists_representation hBinary
  change generatedFiltrationSpace X ⟨n, lt_of_le_of_lt hn (Nat.lt_succ_self T)⟩ ≤
    MeasurableSpace.comap (priceHistory (X := X) n hn) inferInstance
  refine iSup₂_le fun s hs ↦ ?_
  rw [← measurable_iff_comap_le]
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ s
  · rw [hX0]
    exact measurable_const
  · have hj : j.1 + 1 ≤ n := hs
    let i : Fin n := ⟨j.1, hj⟩
    have hcoord :
        X j.succ = fun ω ↦ priceHistory (X := X) n hn ω i := by
      funext ω
      have hindex :
          j.succ = ⟨j.1 + 1, lt_of_lt_of_le (Nat.succ_lt_succ i.2) (Nat.succ_le_succ hn)⟩ := by
        ext
        rfl
      rw [hindex]
      simp [priceHistory, i]
    rw [hcoord]
    exact (measurable_pi_apply i).comp (comap_measurable (priceHistory (X := X) n hn))

/-- The binary update rule can be written using `priceHistory`. -/
lemma binaryStep_eq_priceHistory
    {x0 : ℝ}
    {D : Fin T → Ω → {x : ℝ // x = -1 ∨ x = 1}}
    {f : ∀ n : Fin T, (Fin n.1 → ℝ) → {x : ℝ // x = -1 ∨ x = 1} → ℝ}
    (hX0 : X 0 = fun _ ↦ x0)
    (hStep : ∀ n : Fin T,
      X ⟨n.1 + 1, Nat.succ_lt_succ n.2⟩ =
        fun ω ↦ f n (binaryModelHistory X n ω) (D n ω))
    (n : ℕ) (hn : n < T) :
    X ⟨n + 1, Nat.succ_lt_succ hn⟩ =
      fun ω ↦ f ⟨n, hn⟩ (priceHistory (X := X) n (Nat.le_of_lt hn) ω) (D ⟨n, hn⟩ ω) := by
  exact hStep ⟨n, hn⟩

/-- The length-`n` price history is a deterministic function of the
length-`n` innovation history. -/
lemma priceHistory_eq_priceHistoryFromInnovation
    {x0 : ℝ}
    {D : Fin T → Ω → {x : ℝ // x = -1 ∨ x = 1}}
    {f : ∀ n : Fin T, (Fin n.1 → ℝ) → {x : ℝ // x = -1 ∨ x = 1} → ℝ}
    (hX0 : X 0 = fun _ ↦ x0)
    (hStep : ∀ n : Fin T,
      X ⟨n.1 + 1, Nat.succ_lt_succ n.2⟩ =
        fun ω ↦ f n (binaryModelHistory X n ω) (D n ω)) :
    ∀ n : ℕ, (hn : n ≤ T) →
      priceHistory (X := X) n hn =
        fun ω ↦ priceHistoryFromInnovation (T := T) x0 f n hn
          (innovationHistory (T := T) D n hn ω)
  | 0, _ => by
      funext ω
      ext i
      exact nomatch i
  | n + 1, hn => by
      funext ω
      ext i
      obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
      · rw [priceHistoryFromInnovation_castSucc]
        exact congrFun (congrFun
          (priceHistory_eq_priceHistoryFromInnovation hX0 hStep n (Nat.le_of_succ_le hn)) ω) j
      · let nFin : Fin T := ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) hn⟩
        have hω :=
          congrFun (binaryStep_eq_priceHistory (X := X) hX0 hStep n (lt_of_lt_of_le
            (Nat.lt_succ_self n) hn)) ω
        have hprefix :=
          congrFun (priceHistory_eq_priceHistoryFromInnovation hX0 hStep n
            (Nat.le_of_succ_le hn)) ω
        rw [priceHistoryFromInnovation_last]
        exact hω.trans (congrArg (fun hist ↦ f nFin hist (D nFin ω)) hprefix)

/-- The realized price history factors through the finite innovation history. -/
lemma priceHistory_factorsThrough_innovationHistory
    {x0 : ℝ}
    {D : Fin T → Ω → {x : ℝ // x = -1 ∨ x = 1}}
    {f : ∀ n : Fin T, (Fin n.1 → ℝ) → {x : ℝ // x = -1 ∨ x = 1} → ℝ}
    (hX0 : X 0 = fun _ ↦ x0)
    (hStep : ∀ n : Fin T,
      X ⟨n.1 + 1, Nat.succ_lt_succ n.2⟩ =
        fun ω ↦ f n (binaryModelHistory X n ω) (D n ω))
    (n : ℕ) (hn : n ≤ T) :
    (priceHistory (X := X) n hn).FactorsThrough (innovationHistory (T := T) D n hn) := by
  rw [Function.factorsThrough_iff]
  refine ⟨priceHistoryFromInnovation (T := T) x0 f n hn, ?_⟩
  exact priceHistory_eq_priceHistoryFromInnovation (X := X) hX0 hStep n hn

/-- Every finite positive-time price history of a binary model takes
only finitely many values. -/
lemma priceHistory_range_finite (hBinary : IsBinaryModel X) (n : ℕ) (hn : n ≤ T) :
    (Set.range (priceHistory (X := X) n hn)).Finite := by
  classical
  obtain ⟨x0, hX0, D, hD, f, hStep⟩ := IsBinaryModel.exists_representation hBinary
  have hRangeBinary : ({x : ℝ | x = -1 ∨ x = 1} : Set ℝ).Finite :=
    (Set.finite_singleton (-1 : ℝ)).union (Set.finite_singleton (1 : ℝ))
  have hFactor :
      (priceHistory (X := X) n hn).FactorsThrough (innovationHistory (T := T) D n hn) :=
    priceHistory_factorsThrough_innovationHistory (X := X) hX0 hStep n hn
  -- The innovation history takes values in a finite function space, so every factor through it
  -- has finite range.
  exact @finite_range_of_factorsThrough_finite _ _ _
    (@Pi.finite (Fin n) (fun _ ↦ {x : ℝ // x = -1 ∨ x = 1}) inferInstance
      (fun _ ↦ hRangeBinary.to_subtype)) inferInstance _ _ hFactor

/-- Truncating a binary model at the final time preserves the binary-model
structure. -/
lemma IsBinaryModel.castSucc
    {n : ℕ} {Y : Fin (n + 2) → Ω → ℝ} (hY : IsBinaryModel Y) :
    IsBinaryModel (fun i : Fin (n + 1) ↦ Y i.castSucc) := by
  obtain ⟨x0, hY0, D, hD, f, hStep⟩ := IsBinaryModel.exists_representation hY
  refine ⟨fun i ↦ hY.isStochasticProcess i.castSucc, x0, ?_, ?_⟩
  · exact hY0
  · refine ⟨fun i : Fin n ↦ D i.castSucc, ?_, fun i : Fin n ↦ f i.castSucc, ?_⟩
    · intro i
      exact hD i.castSucc
    · intro i
      exact hStep i.castSucc

end

end ProbabilityTheory

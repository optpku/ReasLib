/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.BinaryModel
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# The Cox–Ross–Rubinstein price process

On a finite time horizon, each sign innovation multiplies the current price
by `1 + b` in the up state or `1 + a` in the down state. The price at each
time is the initial price times the product of the preceding factors.
Measurable innovations make this family a stochastic process with the
recursive structure of a binary model.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 9.
-/

public section

open MeasureTheory
open scoped BigOperators

universe u

noncomputable section

namespace ProbabilityTheory.CRR

variable {Ω : Type u}

/-- The one-step multiplicative factor in the Cox--Ross--Rubinstein model, driven by a
`{-1,1}`-valued innovation. The textbook cases `Dₙ = 1` and `Dₙ = -1` give the factors `1 + b`
and `1 + a`, respectively. -/
def factor (a b : ℝ) (d : {x : ℝ // x = -1 ∨ x = 1}) : ℝ :=
  1 + (a + b) / 2 + ((b - a) / 2) * d.1

private def priceProcessAux {T : ℕ} (x0 a b : ℝ)
    (D : Fin T → Ω → {x : ℝ // x = -1 ∨ x = 1}) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ x0
  | n + 1 => fun ω ↦
      (if h : n < T then factor a b (D ⟨n, h⟩ ω) else 1) *
        priceProcessAux x0 a b D n ω

/-- For a fixed horizon `T`, initial value `x0`, and `{-1,1}`-valued driving
sequence `D₁, …, D_T`, the Cox--Ross--Rubinstein price process on times `0, …, T` is the
recursively defined family with `X₀ = x0` and
`X_{n+1} = ρ(D_{n+1}) X_n`, where `ρ(1) = 1 + b` and `ρ(-1) = 1 + a`. In Lean's `0`-based
indexing, `D i` represents the increment `D_{i+1}`. -/
def priceProcess {T : ℕ} (x0 a b : ℝ)
    (D : Fin T → Ω → {x : ℝ // x = -1 ∨ x = 1}) : Fin (T + 1) → Ω → ℝ :=
  fun n ↦ priceProcessAux x0 a b D n.1

/-- At the upward innovation `d = 1`, the affine factor is `1 + b`. -/
@[simp] theorem factor_one (a b : ℝ) :
    factor a b ⟨1, Or.inr rfl⟩ = 1 + b := by
  calc
    factor a b ⟨1, Or.inr rfl⟩
      = 1 + (a + b) / 2 + (b - a) / 2 := by
          simp [factor]
    _ = 1 + b := by ring

/-- At the downward innovation `d = -1`, the affine factor is `1 + a`. -/
@[simp] theorem factor_neg_one (a b : ℝ) :
    factor a b ⟨-1, Or.inl rfl⟩ = 1 + a := by
  calc
    factor a b ⟨-1, Or.inl rfl⟩
      = 1 + (a + b) / 2 + -((b - a) / 2) := by
          simp [factor]
    _ = 1 + a := by ring

/-- The affine factor is measurable on the sign subtype for all real returns `a` and `b`. -/
theorem measurable_factor (a b : ℝ) :
    Measurable (factor a b) := by
  let c : {x : ℝ // x = -1 ∨ x = 1} → ℝ := fun _ ↦ 1 + (a + b) / 2
  let l : {x : ℝ // x = -1 ∨ x = 1} → ℝ := fun d ↦ ((b - a) / 2) * d.1
  have hc : Measurable c := measurable_const
  have hl : Measurable l := measurable_const.mul measurable_subtype_coe
  change Measurable (c + l)
  exact hc.add hl

private theorem priceProcessAux_eq_prod {T : ℕ} (x0 a b : ℝ)
    (D : Fin T → Ω → {x : ℝ // x = -1 ∨ x = 1}) :
    ∀ n ω (hn : n ≤ T),
      priceProcessAux x0 a b D n ω =
        x0 * ∏ i : Fin n, factor a b (D (i.castLE hn) ω)
  | 0, ω, _ => by simp [priceProcessAux]
  | n + 1, ω, hn => by
      have h : n < T := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn
      have hlast : (Fin.last n).castLE hn = ⟨n, h⟩ := Fin.ext rfl
      have hcast (i : Fin n) : i.castSucc.castLE hn = i.castLE (Nat.le_of_lt h) :=
        Fin.ext rfl
      simp only [priceProcessAux, dite_eq_left h]
      rw [priceProcessAux_eq_prod x0 a b D n ω (Nat.le_of_lt h)]
      rw [show
        ∏ i : Fin (n + 1), factor a b (D (i.castLE hn) ω) =
          (∏ i : Fin n, factor a b (D (i.castLE (Nat.le_of_lt h)) ω)) *
            factor a b (D ⟨n, h⟩ ω) by
          simp only [Fin.prod_univ_castSucc, hlast, hcast]]
      ring

private theorem measurable_priceProcessAux {T : ℕ} (x0 a b : ℝ)
    [MeasurableSpace Ω] (D : Fin T → Ω → {x : ℝ // x = -1 ∨ x = 1})
    (hD : ∀ n, Measurable (D n)) :
    ∀ n, Measurable (priceProcessAux x0 a b D n)
  | 0 => by simp [priceProcessAux]
  | n + 1 => by
      by_cases h : n < T
      · simp only [priceProcessAux, dite_eq_left h]
        exact ((measurable_factor a b).comp (hD ⟨n, h⟩)).mul
          (measurable_priceProcessAux x0 a b D hD n)
      · simpa [priceProcessAux, h] using
          measurable_priceProcessAux x0 a b D hD n

/-- At time `n`, the Cox--Ross--Rubinstein price is `x0` times the product of the first
`n.1` innovation factors. -/
theorem priceProcess_eq_prod {T : ℕ} (x0 a b : ℝ)
    (D : Fin T → Ω → {x : ℝ // x = -1 ∨ x = 1}) (n : Fin (T + 1)) (ω : Ω) :
    priceProcess x0 a b D n ω =
      x0 * ∏ i : Fin n.1, factor a b (D (i.castLE (Nat.lt_succ_iff.mp n.2)) ω) := by
  simpa [priceProcess] using
    priceProcessAux_eq_prod x0 a b D n.1 ω (Nat.lt_succ_iff.mp n.2)

/-- The Cox--Ross--Rubinstein process satisfies the one-step recursion
`X_{n+1} = ρ(D_{n+1}) X_n`, where `ρ(1) = 1 + b` and `ρ(-1) = 1 + a`. -/
theorem priceProcess_succ {T : ℕ} (x0 a b : ℝ)
    (D : Fin T → Ω → {x : ℝ // x = -1 ∨ x = 1}) (n : Fin T) (ω : Ω) :
    priceProcess x0 a b D n.succ ω =
      factor a b (D n ω) *
        priceProcess x0 a b D n.castSucc ω := by
  simp [priceProcess, priceProcessAux, n.2]

/-- The initial value of the Cox--Ross--Rubinstein process is `x0`. -/
@[simp] theorem priceProcess_zero {T : ℕ} (x0 a b : ℝ)
    (D : Fin T → Ω → {x : ℝ // x = -1 ∨ x = 1}) (ω : Ω) :
    priceProcess x0 a b D 0 ω = x0 := by
  simp [priceProcess, priceProcessAux]

section MeasurableDrivers

variable [MeasurableSpace Ω]

/-- If every driver `D n` is measurable on `Ω`, then every time marginal of the
Cox--Ross--Rubinstein price process is measurable. -/
theorem isStochasticProcess_priceProcess {T : ℕ} (x0 a b : ℝ)
    (D : Fin T → Ω → {x : ℝ // x = -1 ∨ x = 1}) (hD : ∀ n, Measurable (D n)) :
    IsStochasticProcess (priceProcess x0 a b D) := by
  intro n
  simpa [priceProcess] using
    measurable_priceProcessAux x0 a b D hD n.1

/-- With measurable sign innovations `D n`, the Cox--Ross--Rubinstein price process is a binary
model. Its update multiplies the latest price by the factor for the current innovation, starting
from `x0`. -/
theorem priceProcess_isBinaryModel {T : ℕ} (x0 a b : ℝ)
    (D : Fin T → Ω → {x : ℝ // x = -1 ∨ x = 1}) (hD : ∀ n, Measurable (D n)) :
    IsBinaryModel (priceProcess x0 a b D) := by
  refine ⟨isStochasticProcess_priceProcess x0 a b D hD, x0, ?_, D, hD, ?_⟩
  · funext ω
    simp
  · refine ⟨fun
      | ⟨0, _⟩, _history, d => factor a b d * x0
      | ⟨m + 1, _⟩, history, d =>
          factor a b d * history ⟨m, Nat.lt_succ_self m⟩, ?_⟩
    intro n
    obtain ⟨n, hn⟩ := n
    cases n with
    | zero =>
        funext ω
        simpa using
          priceProcess_succ x0 a b D ⟨0, hn⟩ ω
    | succ m =>
        funext ω
        change priceProcess x0 a b D ⟨m + 1 + 1, Nat.succ_lt_succ hn⟩ ω =
          factor a b (D ⟨m + 1, hn⟩ ω) *
            binaryModelHistory (priceProcess x0 a b D) ⟨m + 1, hn⟩ ω
              ⟨m, Nat.lt_succ_self m⟩
        rw [binaryModelHistory_apply]
        exact priceProcess_succ x0 a b D ⟨m + 1, hn⟩ ω

end MeasurableDrivers

end ProbabilityTheory.CRR

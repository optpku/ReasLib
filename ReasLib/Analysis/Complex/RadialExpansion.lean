/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Tactic.Ring

/-!
# Radial divided differences of complex-valued families

A radial expansion expresses the difference between a family at the real
parameter `α` and its value at `1` as `1 - α` times a remainder.
The family and remainder are jointly continuous wherever the complex
argument is nonzero. The module supplies expansions for
parameter-independent functions and the parameter itself, and combines
expansions under addition, multiplication, conjugation, natural powers,
and finite sums.
-/

@[expose] public section

open scoped BigOperators

namespace Complex

/-- An exact radial divided difference about the real parameter `1`.
The expansion supplies a remainder with the identity valid for all `α` and `z`.
The value and the remainder are jointly continuous at every pair with `z ≠ 0`. -/
structure RadialExpansion (f : ℝ → ℂ → ℂ) where
  remainder : ℝ → ℂ → ℂ
  identity : ∀ α z, f α z = f 1 z + ((1 - α : ℝ) : ℂ) * remainder α z
  continuous_value : ∀ p : ℝ × ℂ, p.2 ≠ 0 →
    ContinuousAt (fun q : ℝ × ℂ ↦ f q.1 q.2) p
  continuous_remainder : ∀ p : ℝ × ℂ, p.2 ≠ 0 →
    ContinuousAt (fun q : ℝ × ℂ ↦ remainder q.1 q.2) p

namespace RadialExpansion

variable {f g : ℝ → ℂ → ℂ}

/-- The slice at real parameter `1` is continuous as a function of the pair at every point with nonzero complex coordinate. -/
theorem continuous_base (F : RadialExpansion f) (p : ℝ × ℂ) (hp : p.2 ≠ 0) :
    ContinuousAt (fun q : ℝ × ℂ ↦ f 1 q.2) p :=
  (F.continuous_value (1, p.2) hp).comp (x := p)
    (f := fun q : ℝ × ℂ ↦ ((1 : ℝ), q.2))
    (continuousAt_const.prodMk continuousAt_snd)

/-- A family independent of the real parameter has zero remainder if it is continuous at every nonzero complex argument. -/
noncomputable def constant (g : ℂ → ℂ)
    (hg : ∀ z : ℂ, z ≠ 0 → ContinuousAt g z) :
    RadialExpansion (fun _ z ↦ g z) where
  remainder _ _ := 0
  identity _ _ := by simp
  continuous_value p hp := (hg p.2 hp).comp
    (f := fun q : ℝ × ℂ ↦ q.2) (x := p) continuousAt_snd
  continuous_remainder _ _ := continuousAt_const

/-- The real parameter embedded in `ℂ` has constant radial remainder `-1`. -/
noncomputable def discount : RadialExpansion (fun α _ ↦ (α : ℂ)) where
  remainder _ _ := -1
  identity α _ := by
    simp only [Complex.ofReal_sub, Complex.ofReal_one]
    ring
  continuous_value p _ := Complex.continuous_ofReal.continuousAt.comp
    (f := fun q : ℝ × ℂ ↦ q.1) (x := p) continuousAt_fst
  continuous_remainder _ _ := continuousAt_const

/-- Pointwise addition of families adds their radial remainders. -/
noncomputable def add (F : RadialExpansion f) (G : RadialExpansion g) :
    RadialExpansion (fun α z ↦ f α z + g α z) where
  remainder α z := F.remainder α z + G.remainder α z
  identity α z := by rw [F.identity α z, G.identity α z]; ring
  continuous_value p hp := (F.continuous_value p hp).add (G.continuous_value p hp)
  continuous_remainder p hp := (F.continuous_remainder p hp).add (G.continuous_remainder p hp)

/-- Pointwise negation of a family negates its radial remainder. -/
noncomputable def neg (F : RadialExpansion f) :
    RadialExpansion (fun α z ↦ -f α z) where
  remainder α z := -F.remainder α z
  identity α z := by rw [F.identity α z]; ring
  continuous_value p hp := (F.continuous_value p hp).neg
  continuous_remainder p hp := (F.continuous_remainder p hp).neg

/-- Pointwise subtraction of families subtracts their radial remainders. -/
noncomputable def sub (F : RadialExpansion f) (G : RadialExpansion g) :
    RadialExpansion (fun α z ↦ f α z - g α z) := by
  simpa only [sub_eq_add_neg] using F.add G.neg

/-- The radial remainder of a product uses the first remainder times the second value
plus the first base value times the second remainder. -/
noncomputable def mul (F : RadialExpansion f) (G : RadialExpansion g) :
    RadialExpansion (fun α z ↦ f α z * g α z) where
  remainder α z := F.remainder α z * g α z + f 1 z * G.remainder α z
  identity α z := by rw [F.identity α z, G.identity α z]; ring
  continuous_value p hp := (F.continuous_value p hp).mul (G.continuous_value p hp)
  continuous_remainder p hp := ((F.continuous_remainder p hp).mul
    (G.continuous_value p hp)).add
    ((F.continuous_base p hp).mul (G.continuous_remainder p hp))

/-- Complex conjugation of a family conjugates its radial remainder. -/
noncomputable def star (F : RadialExpansion f) :
    RadialExpansion (fun α z ↦ star (f α z)) where
  remainder α z := Star.star (F.remainder α z)
  identity α z := by
    rw [F.identity α z]
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
  continuous_value p hp := (F.continuous_value p hp).star
  continuous_remainder p hp := (F.continuous_remainder p hp).star

/-- Natural powers have radial expansions obtained by iterating the product rule,
starting with the constant expansion of `1`. -/
noncomputable def pow (F : RadialExpansion f) (n : ℕ) :
    RadialExpansion (fun α z ↦ f α z ^ n) := by
  induction n with
  | zero => simpa using constant (fun _ ↦ (1 : ℂ)) (fun _ _ ↦ continuousAt_const)
  | succ n ih => simpa only [pow_succ] using ih.mul F

/-- The radial remainder of a finite sum is the sum of the radial remainders. -/
noncomputable def sum {ι : Type*} [Fintype ι] (f : ι → ℝ → ℂ → ℂ)
    (F : ∀ i, RadialExpansion (f i)) :
    RadialExpansion (fun α z ↦ ∑ i, f i α z) where
  remainder α z := ∑ i, (F i).remainder α z
  identity α z := by
    calc
      (∑ i, f i α z) =
          ∑ i, (f i 1 z + ((1 - α : ℝ) : ℂ) * (F i).remainder α z) :=
        Finset.sum_congr rfl (fun i _ ↦ (F i).identity α z)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  continuous_value p hp := tendsto_finsetSum Finset.univ
    (fun i _ ↦ (F i).continuous_value p hp)
  continuous_remainder p hp := tendsto_finsetSum Finset.univ
    (fun i _ ↦ (F i).continuous_remainder p hp)

/-- A constant complex value has zero radial remainder. -/
noncomputable def const (a : ℂ) :
    RadialExpansion (fun _ _ ↦ a) :=
  RadialExpansion.constant _ (fun _ _ ↦ continuousAt_const)

/-- Complex inversion viewed as a family independent of the real parameter has zero radial remainder. -/
noncomputable def inv : RadialExpansion (fun _ z ↦ z⁻¹) :=
  RadialExpansion.constant _ (fun _ hz ↦ continuousAt_inv₀ hz)

end RadialExpansion

end Complex

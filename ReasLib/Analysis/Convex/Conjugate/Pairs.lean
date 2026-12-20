/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zhiyan Wang, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.Conjugate.Coordinate
import ReasLib.Data.EReal.RealBounds
import Mathlib.Tactic.Linarith

/-!
# Minimal pairs in the generalized Fenchel inequality

A generalized Fenchel pair consists of two extended-real functions on real
coordinate space whose sum bounds the dot product at every pair of arguments.
For any such pair, each function bounds the Fenchel conjugate of the other.
A pair is minimal in the pointwise product order exactly when the two functions
are Fenchel conjugates of each other.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 12.
-/

@[expose] public section

open scoped Matrix

/-- A pair of functions `(f, g) : (ℝ^n → [-∞, ∞]) × (ℝ^n → [-∞, ∞])` satisfies the
generalized Fenchel inequality if `⟪x, y⟫ ≤ f x + g y` for all `x, y ∈ ℝ^n`. -/
def SatisfiesGeneralizedFenchelInequality (n : Nat)
    (p : ((Fin n → Real) → EReal) × ((Fin n → Real) → EReal)) : Prop :=
  ∀ x y : Fin n → Real, ((x ⬝ᵥ y : Real) : EReal) ≤ p.1 x + p.2 y

/-- The set `𝓦` of all pairs `(f, g)` satisfying the generalized Fenchel inequality. -/
abbrev GeneralizedFenchelPairs (n : Nat) :=
  {p : ((Fin n → Real) → EReal) × ((Fin n → Real) → EReal) //
    SatisfiesGeneralizedFenchelInequality n p}

/-- From the generalized Fenchel inequality for `(f, g)`, we get the pointwise bound `f* ≤ g`. -/
lemma satisfiesGeneralizedFenchelInequality_conjugate_le_snd (n : Nat)
    {f g : (Fin n → Real) → EReal} (h : SatisfiesGeneralizedFenchelInequality n (f, g)) :
    ∀ y : Fin n → Real, ERealConvex.fenchelConjugate f y ≤ g y := by
  intro y
  unfold ERealConvex.fenchelConjugate
  refine sSup_le ?_
  rintro z ⟨x, rfl⟩
  have h' : ((x ⬝ᵥ y : Real) : EReal) ≤ g y + f x := by
    simpa [add_comm, add_left_comm, add_assoc] using h x y
  exact EReal.sub_le_of_le_add h'

/-- A generalized Fenchel pair cannot take the value `⊥` in either component. -/
lemma satisfiesGeneralizedFenchelInequality_no_bot (n : Nat)
    {f g : (Fin n → Real) → EReal} (h : SatisfiesGeneralizedFenchelInequality n (f, g)) :
    (∀ x : Fin n → Real, f x ≠ (⊥ : EReal)) ∧ (∀ y : Fin n → Real, g y ≠ (⊥ : EReal)) := by
  constructor
  · intro x hx
    have hcontra : ¬ ((0 : Real) : EReal) ≤ (⊥ : EReal) := by simp
    have : ((0 : Real) : EReal) ≤ (⊥ : EReal) := by
      simpa [SatisfiesGeneralizedFenchelInequality, hx] using (h x 0)
    exact (hcontra this).elim
  · intro y hy
    have hcontra : ¬ ((0 : Real) : EReal) ≤ (⊥ : EReal) := by simp
    have : ((0 : Real) : EReal) ≤ (⊥ : EReal) := by
      simpa [SatisfiesGeneralizedFenchelInequality, hy] using (h 0 y)
    exact (hcontra this).elim

/-- A minimal generalized Fenchel pair has some point where the first component is not `⊤`. -/
private lemma generalizedFenchelPairs_exists_fst_ne_top_of_isMin (n : Nat) (p : GeneralizedFenchelPairs n)
    (hpmin : IsMin p) : ∃ x : Fin n → Real, p.1.1 x ≠ (⊤ : EReal) := by
  classical
  rcases p with ⟨⟨f, g⟩, hp⟩
  by_contra h
  push_neg at h
  have hf_top : ∀ x : Fin n → Real, f x = (⊤ : EReal) := h
  have hg_ne_bot :
      ∀ y : Fin n → Real, g y ≠ (⊥ : EReal) :=
    (satisfiesGeneralizedFenchelInequality_no_bot (n := n) (f := f) (g := g) hp).2
  by_cases hg_top : ∀ y : Fin n → Real, g y = (⊤ : EReal)
  · let g' : (Fin n → Real) → EReal := fun _ => (0 : EReal)
    have hg'le : g' ≤ g := by
      intro y
      simp [g', hg_top y]
    have hg'ne_bot : ∀ y : Fin n → Real, g' y ≠ (⊥ : EReal) := by
      intro y
      simp [g']
    have hp' : SatisfiesGeneralizedFenchelInequality n (f, g') := by
      intro x y
      have : f x = (⊤ : EReal) := hf_top x
      have htop : (f x + g' y) = (⊤ : EReal) := by
        -- `⊤ + a = ⊤` when `a ≠ ⊥`.
        by_cases hgy : g' y = (⊥ : EReal)
        · exact (hg'ne_bot y hgy).elim
        · simp [this, g']
      simp [htop]
    let p' : GeneralizedFenchelPairs n := ⟨(f, g'), hp'⟩
    have hp'le : p' ≤ (⟨(f, g), hp⟩ : GeneralizedFenchelPairs n) := by
      change (f, g') ≤ (f, g)
      exact ⟨le_rfl, hg'le⟩
    have hle : (⟨(f, g), hp⟩ : GeneralizedFenchelPairs n) ≤ p' := hpmin (b := p') hp'le
    have hg_le : g ≤ g' := by
      have : (f, g) ≤ (f, g') := by simpa [p'] using hle
      exact this.2
    have : (⊤ : EReal) ≤ (0 : EReal) := by
      simpa [hg_top 0, g'] using hg_le 0
    exact (not_top_le_coe 0 this).elim
  · rcases not_forall.1 hg_top with ⟨y0, hy0'⟩
    have hy0 : g y0 ≠ (⊤ : EReal) := by simpa using hy0'
    have hy0_ne_bot : g y0 ≠ (⊥ : EReal) := hg_ne_bot y0
    set r : Real := (g y0).toReal
    have hgr : g y0 = (r : EReal) := by
      simpa [r] using (EReal.coe_toReal (x := g y0) hy0 hy0_ne_bot).symm
    let g' : (Fin n → Real) → EReal := fun y => if y = y0 then ((r - 1 : Real) : EReal) else g y
    have hg'le : g' ≤ g := by
      intro y
      by_cases hy : y = y0
      · subst hy
        have hreal : (r - 1 : Real) ≤ r := by linarith
        have hcoe : ((r - 1 : Real) : EReal) ≤ (r : EReal) :=
          (EReal.coe_le_coe_iff).2 hreal
        simpa [g', hgr] using hcoe
      · simp [g', hy]
    have hg'ne_bot : ∀ y : Fin n → Real, g' y ≠ (⊥ : EReal) := by
      intro y
      by_cases hy : y = y0
      · subst hy
        have : ((r - 1 : Real) : EReal) ≠ (⊥ : EReal) := by
          simpa using (EReal.coe_ne_bot (r - 1))
        simpa [g'] using this
      · simpa [g', hy] using hg_ne_bot y
    have hp' : SatisfiesGeneralizedFenchelInequality n (f, g') := by
      intro x y
      have : f x = (⊤ : EReal) := hf_top x
      have htop : (f x + g' y) = (⊤ : EReal) := by
        by_cases hgy : g' y = (⊥ : EReal)
        · exact (hg'ne_bot y hgy).elim
        · simp [this, hgy]
      simp [htop]
    let p' : GeneralizedFenchelPairs n := ⟨(f, g'), hp'⟩
    have hp'le : p' ≤ (⟨(f, g), hp⟩ : GeneralizedFenchelPairs n) := by
      change (f, g') ≤ (f, g)
      exact ⟨le_rfl, hg'le⟩
    have hle : (⟨(f, g), hp⟩ : GeneralizedFenchelPairs n) ≤ p' := hpmin (b := p') hp'le
    have hg_le : g ≤ g' := by
      have : (f, g) ≤ (f, g') := by simpa [p'] using hle
      exact this.2
    have : (r : EReal) ≤ ((r - 1 : Real) : EReal) := by
      have := hg_le y0
      simpa [g', hgr] using this
    have : r ≤ r - 1 := (EReal.coe_le_coe_iff).1 this
    linarith

/-- A minimal generalized Fenchel pair has some point where the second component is not `⊤`. -/
private lemma generalizedFenchelPairs_exists_snd_ne_top_of_isMin (n : Nat) (p : GeneralizedFenchelPairs n)
    (hpmin : IsMin p) : ∃ y : Fin n → Real, p.1.2 y ≠ (⊤ : EReal) := by
  classical
  rcases p with ⟨⟨f, g⟩, hp⟩
  by_contra h
  push_neg at h
  have hg_top : ∀ y : Fin n → Real, g y = (⊤ : EReal) := h
  have hf_ne_bot :
      ∀ x : Fin n → Real, f x ≠ (⊥ : EReal) :=
    (satisfiesGeneralizedFenchelInequality_no_bot (n := n) (f := f) (g := g) hp).1
  by_cases hf_top : ∀ x : Fin n → Real, f x = (⊤ : EReal)
  · let f' : (Fin n → Real) → EReal := fun _ => (0 : EReal)
    have hf'le : f' ≤ f := by
      intro x
      simp [f', hf_top x]
    have hf'ne_bot : ∀ x : Fin n → Real, f' x ≠ (⊥ : EReal) := by
      intro x
      simp [f']
    have hp' : SatisfiesGeneralizedFenchelInequality n (f', g) := by
      intro x y
      have : g y = (⊤ : EReal) := hg_top y
      have htop : (f' x + g y) = (⊤ : EReal) := by
        by_cases hfx : f' x = (⊥ : EReal)
        · exact (hf'ne_bot x hfx).elim
        · simp [f', this]
      simp [htop]
    let p' : GeneralizedFenchelPairs n := ⟨(f', g), hp'⟩
    have hp'le : p' ≤ (⟨(f, g), hp⟩ : GeneralizedFenchelPairs n) := by
      change (f', g) ≤ (f, g)
      exact ⟨hf'le, le_rfl⟩
    have hle : (⟨(f, g), hp⟩ : GeneralizedFenchelPairs n) ≤ p' := hpmin (b := p') hp'le
    have hf_le : f ≤ f' := by
      have : (f, g) ≤ (f', g) := by simpa [p'] using hle
      exact this.1
    have : (⊤ : EReal) ≤ (0 : EReal) := by
      simpa [hf_top 0, f'] using hf_le 0
    exact (not_top_le_coe 0 this).elim
  · rcases not_forall.1 hf_top with ⟨x0, hx0'⟩
    have hx0 : f x0 ≠ (⊤ : EReal) := by simpa using hx0'
    have hx0_ne_bot : f x0 ≠ (⊥ : EReal) := hf_ne_bot x0
    set r : Real := (f x0).toReal
    have hfr : f x0 = (r : EReal) := by
      simpa [r] using (EReal.coe_toReal (x := f x0) hx0 hx0_ne_bot).symm
    let f' : (Fin n → Real) → EReal := fun x => if x = x0 then ((r - 1 : Real) : EReal) else f x
    have hf'le : f' ≤ f := by
      intro x
      by_cases hx : x = x0
      · subst hx
        have hreal : (r - 1 : Real) ≤ r := by linarith
        have hcoe : ((r - 1 : Real) : EReal) ≤ (r : EReal) :=
          (EReal.coe_le_coe_iff).2 hreal
        simpa [f', hfr] using hcoe
      · simp [f', hx]
    have hf'ne_bot : ∀ x : Fin n → Real, f' x ≠ (⊥ : EReal) := by
      intro x
      by_cases hx : x = x0
      · subst hx
        have : ((r - 1 : Real) : EReal) ≠ (⊥ : EReal) := by
          simpa using (EReal.coe_ne_bot (r - 1))
        simpa [f'] using this
      · simpa [f', hx] using hf_ne_bot x
    have hp' : SatisfiesGeneralizedFenchelInequality n (f', g) := by
      intro x y
      have : g y = (⊤ : EReal) := hg_top y
      have htop : (f' x + g y) = (⊤ : EReal) := by
        by_cases hfx : f' x = (⊥ : EReal)
        · exact (hf'ne_bot x hfx).elim
        · simp [this, hfx]
      simp [htop]
    let p' : GeneralizedFenchelPairs n := ⟨(f', g), hp'⟩
    have hp'le : p' ≤ (⟨(f, g), hp⟩ : GeneralizedFenchelPairs n) := by
      change (f', g) ≤ (f, g)
      exact ⟨hf'le, le_rfl⟩
    have hle : (⟨(f, g), hp⟩ : GeneralizedFenchelPairs n) ≤ p' := hpmin (b := p') hp'le
    have hf_le : f ≤ f' := by
      have : (f, g) ≤ (f', g) := by simpa [p'] using hle
      exact this.1
    have : (r : EReal) ≤ ((r - 1 : Real) : EReal) := by
      have := hf_le x0
      simpa [f', hfr] using this
    have : r ≤ r - 1 := (EReal.coe_le_coe_iff).1 this
    linarith

/-- Under the generalized Fenchel inequality, swapping the pair preserves the property. -/
lemma satisfiesGeneralizedFenchelInequality_swap (n : Nat) {f g : (Fin n → Real) → EReal}
    (h : SatisfiesGeneralizedFenchelInequality n (f, g)) :
    SatisfiesGeneralizedFenchelInequality n (g, f) := by
  intro x y
  have := h y x
  simpa [dotProduct_comm, add_comm, add_left_comm, add_assoc] using this

/-- Fenchel's inequality: the pair `(f, f*)` satisfies the generalized Fenchel inequality. -/
lemma satisfiesGeneralizedFenchelInequality_self_conjugate (n : Nat) {f : (Fin n → Real) → EReal}
    (hf_bot : ∀ x : Fin n → Real, f x ≠ (⊥ : EReal))
    (hf_top : ∃ x0 : Fin n → Real, f x0 ≠ (⊤ : EReal)) :
    SatisfiesGeneralizedFenchelInequality n (f, ERealConvex.fenchelConjugate f) := by
  intro x y
  obtain ⟨z, hz⟩ := hf_top
  have hp : IsProperExtendedRealFunction f := ⟨hf_bot, z, lt_top_iff_ne_top.mpr hz⟩
  change ((x ⬝ᵥ y : ℝ) : EReal) ≤ f x + ERealConvex.fenchelConjugate f y
  rw [ERealConvex.fenchelConjugate_eq_conjugate_function]
  have hpair : (dotProductEquiv ℝ (Fin n) y) x = x ⬝ᵥ y := dotProduct_comm y x
  simpa only [hpair] using (fenchel_inequality f x (dotProductEquiv ℝ (Fin n) y) hp)

/-- For `𝓦` the set of pairs satisfying the generalized Fenchel inequality, ordered by
`(f', g') ≼ (f, g)` meaning `f' ≤ f` and `g' ≤ g` pointwise, a pair is a minimal element of `𝓦`
if and only if `f` and `g` are mutually conjugate, i.e. `g = f^*` and `f = g^*` for the
coordinate Fenchel conjugates. -/
theorem generalizedFenchelPairs_isMin_iff_mutuallyConjugate (n : Nat)
    (p : GeneralizedFenchelPairs n) :
    IsMin p ↔
      p.1.2 = ERealConvex.fenchelConjugate p.1.1 ∧ p.1.1 = ERealConvex.fenchelConjugate p.1.2 := by
  classical
  rcases p with ⟨⟨f, g⟩, hp⟩
  constructor
  · intro hpmin
    have hf_bot : ∀ x : Fin n → Real, f x ≠ (⊥ : EReal) :=
      (satisfiesGeneralizedFenchelInequality_no_bot (n := n) (f := f) (g := g) hp).1
    have hg_bot : ∀ y : Fin n → Real, g y ≠ (⊥ : EReal) :=
      (satisfiesGeneralizedFenchelInequality_no_bot (n := n) (f := f) (g := g) hp).2
    have hf_top : ∃ x0 : Fin n → Real, f x0 ≠ (⊤ : EReal) :=
      generalizedFenchelPairs_exists_fst_ne_top_of_isMin (n := n) (p := ⟨(f, g), hp⟩) hpmin
    have hg_top : ∃ y0 : Fin n → Real, g y0 ≠ (⊤ : EReal) :=
      generalizedFenchelPairs_exists_snd_ne_top_of_isMin (n := n) (p := ⟨(f, g), hp⟩) hpmin
    have hfg : ∀ y : Fin n → Real, ERealConvex.fenchelConjugate f y ≤ g y :=
      satisfiesGeneralizedFenchelInequality_conjugate_le_snd (n := n) (f := f) (g := g) hp
    -- Compare `p` with `(f, f*)`.
    have hp_self : SatisfiesGeneralizedFenchelInequality n (f, ERealConvex.fenchelConjugate f) :=
      satisfiesGeneralizedFenchelInequality_self_conjugate (n := n) (f := f) hf_bot hf_top
    let q : GeneralizedFenchelPairs n := ⟨(f, ERealConvex.fenchelConjugate f), hp_self⟩
    have hqle : q ≤ (⟨(f, g), hp⟩ : GeneralizedFenchelPairs n) := by
      change (f, ERealConvex.fenchelConjugate f) ≤ (f, g)
      exact ⟨le_rfl, hfg⟩
    have hp_le_q : (⟨(f, g), hp⟩ : GeneralizedFenchelPairs n) ≤ q := hpmin (b := q) hqle
    have hg_le : g ≤ ERealConvex.fenchelConjugate f := by
      have : (f, g) ≤ (f, ERealConvex.fenchelConjugate f) := by simpa [q] using hp_le_q
      exact this.2
    have hg_eq : g = ERealConvex.fenchelConjugate f := by
      funext y
      exact le_antisymm (hg_le y) (hfg y)
    -- Compare `p` with `(g*, g)`.
    have hswap : SatisfiesGeneralizedFenchelInequality n (g, f) :=
      satisfiesGeneralizedFenchelInequality_swap (n := n) (f := f) (g := g) hp
    have hgf : ∀ x : Fin n → Real, ERealConvex.fenchelConjugate g x ≤ f x :=
      satisfiesGeneralizedFenchelInequality_conjugate_le_snd (n := n) (f := g) (g := f) hswap
    have hp_self_g : SatisfiesGeneralizedFenchelInequality n (g, ERealConvex.fenchelConjugate g) :=
      satisfiesGeneralizedFenchelInequality_self_conjugate (n := n) (f := g) hg_bot hg_top
    have hp_self_g_swap : SatisfiesGeneralizedFenchelInequality n (ERealConvex.fenchelConjugate g, g) :=
      satisfiesGeneralizedFenchelInequality_swap (n := n) (f := g) (g := ERealConvex.fenchelConjugate g) hp_self_g
    let q' : GeneralizedFenchelPairs n := ⟨(ERealConvex.fenchelConjugate g, g), hp_self_g_swap⟩
    have hq'le : q' ≤ (⟨(f, g), hp⟩ : GeneralizedFenchelPairs n) := by
      change (ERealConvex.fenchelConjugate g, g) ≤ (f, g)
      exact ⟨hgf, le_rfl⟩
    have hp_le_q' : (⟨(f, g), hp⟩ : GeneralizedFenchelPairs n) ≤ q' := hpmin (b := q') hq'le
    have hf_le : f ≤ ERealConvex.fenchelConjugate g := by
      have : (f, g) ≤ (ERealConvex.fenchelConjugate g, g) := by simpa [q'] using hp_le_q'
      exact this.1
    have hf_eq : f = ERealConvex.fenchelConjugate g := by
      funext x
      exact le_antisymm (hf_le x) (hgf x)
    exact ⟨hg_eq, hf_eq⟩
  · rintro ⟨hg, hf⟩
    -- Sufficiency: mutual conjugacy implies minimality.
    intro q hqle
    classical
    have hgfun : g = ERealConvex.fenchelConjugate f := by simpa using hg
    have hffun : f = ERealConvex.fenchelConjugate g := by simpa using hf
    rcases q with ⟨⟨f', g'⟩, hq⟩
    have hle : (f', g') ≤ (f, g) := by simpa using hqle
    have hf'le : f' ≤ f := hle.1
    have hg'le : g' ≤ g := hle.2
    have hq_conj : ∀ y : Fin n → Real, ERealConvex.fenchelConjugate f' y ≤ g' y :=
      satisfiesGeneralizedFenchelInequality_conjugate_le_snd (n := n) (f := f') (g := g') hq
    have hq_swap : SatisfiesGeneralizedFenchelInequality n (g', f') :=
      satisfiesGeneralizedFenchelInequality_swap (n := n) (f := f') (g := g') hq
    have hq_conj' : ∀ x : Fin n → Real, ERealConvex.fenchelConjugate g' x ≤ f' x :=
      satisfiesGeneralizedFenchelInequality_conjugate_le_snd (n := n) (f := g') (g := f') hq_swap
    have hanti := fenchelConjugate_antitone (n := n)
    have h_f : ERealConvex.fenchelConjugate f ≤ ERealConvex.fenchelConjugate f' := hanti hf'le
    have h_g : ERealConvex.fenchelConjugate g ≤ ERealConvex.fenchelConjugate g' := hanti hg'le
    have hg_le : g ≤ g' := by
      intro y
      calc
        g y = ERealConvex.fenchelConjugate f y := by simp [hgfun]
        _ ≤ ERealConvex.fenchelConjugate f' y := h_f y
        _ ≤ g' y := hq_conj y
    have hf_le : f ≤ f' := by
      intro x
      calc
        f x = ERealConvex.fenchelConjugate g x := by simp [hffun]
        _ ≤ ERealConvex.fenchelConjugate g' x := h_g x
        _ ≤ f' x := hq_conj' x
    -- Package as `p ≤ q` in the product order.
    change (f, g) ≤ (f', g')
    exact ⟨hf_le, hg_le⟩

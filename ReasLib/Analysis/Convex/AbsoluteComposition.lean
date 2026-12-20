/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zhiyan Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ProperFunctionOn
public import ReasLib.Analysis.FunctionSymmetry.AbsoluteSymmetry
public import ReasLib.Topology.Semicontinuity.EReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex functions of coordinatewise absolute values

For a real-valued function on the nonnegative orthant, composing with
coordinatewise absolute value gives a closed proper convex function exactly
when the original function is lower semicontinuous, convex, finite at the
origin, and coordinatewise nondecreasing.

The forward implication recovers monotonicity from convexity and invariance
under coordinate sign changes. The reverse implication uses the coordinatewise
triangle inequality and monotonicity.
-/

namespace ERealConvex

/-- Pointwise triangle inequality for affine combinations: `| (1-t)x + t y |` is bounded by the
corresponding convex combination of `|x|` and `|y|` when `t ∈ [0,1]`. -/
private theorem abs_combo_le (a b t : Real) (ht0 : 0 ≤ t) (ht1 : 0 ≤ 1 - t) :
    |(1 - t) * a + t * b| ≤ (1 - t) * |a| + t * |b| := by
  calc
    |(1 - t) * a + t * b| ≤ |(1 - t) * a| + |t * b| := by
      simpa [mul_assoc, mul_left_comm, mul_comm, add_comm, add_left_comm, add_assoc] using
        abs_add_le ((1 - t) * a) (t * b)
    _ = |1 - t| * |a| + |t| * |b| := by
      simp [abs_mul]
    _ = (1 - t) * |a| + t * |b| := by
      simp [abs_of_nonneg ht0, abs_of_nonneg ht1]

/-- Let `f : ℝ^n → ℝ` be of the form `f(x) = g(abs x)` with
`g : ℝ^n_+ → ℝ` and `abs x = (|x₁|, …, |xₙ|)`.

Then `f` is closed proper convex on `ℝ^n` iff `g` is lower semicontinuous, convex, finite at `0`,
and non-decreasing (i.e. `0 ≤ y ≤ y' → g y ≤ g y'`). -/
public theorem closedProperConvex_abs_comp_iff (n : Nat) (g : (Fin n → NNReal) → Real) :
    let f : (Fin n → Real) → EReal := fun x => (g (Function.nnabs x) : EReal)
    (LowerSemicontinuous f ∧ ConvexFunction f ∧
        ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) ↔
      (LowerSemicontinuous g ∧ ConvexOn NNReal (Set.univ : Set (Fin n → NNReal)) g ∧
          (∃ c : Real, g 0 = c) ∧ Monotone g) := by
  classical
  intro f
  constructor
  · rintro ⟨hf_lsc, hf_conv, _hf_proper⟩
    have hf_notbot : ∀ x ∈ (Set.univ : Set (Fin n → Real)), f x ≠ (⊥ : EReal) := by
      intro x hx
      simp [f]
    have hf_seg :=
      (convexFunctionOn_iff_segment_inequality (C := (Set.univ : Set (Fin n → Real))) (f := f)
          (hC := convex_univ) (hnotbot := hf_notbot)).1 (by simpa [ConvexFunction] using hf_conv)

    -- Lower semicontinuity of `g` from the restriction of `f` to the nonnegative orthant.
    have hg_lsc_coe :
        LowerSemicontinuous (fun y : Fin n → NNReal => (g y : EReal)) := by
      have hcomp :
          LowerSemicontinuous (fun y : Fin n → NNReal => f (fun i => (y i : Real))) :=
        hf_lsc.comp Function.continuous_coe_nnreal
      have hEq :
          (fun y : Fin n → NNReal => f (fun i => (y i : Real))) = fun y => (g y : EReal) := by
        funext y
        simp [f, Function.nnabs_coe]
      simpa [hEq] using hcomp
    have hg_lsc : LowerSemicontinuous g :=
      lowerSemicontinuous_of_coe_real_toEReal (h := g) hg_lsc_coe

    -- Convexity of `g` from convexity of `f` restricted to the nonnegative orthant.
    have hg_conv : ConvexOn NNReal (Set.univ : Set (Fin n → NNReal)) g := by
      refine ⟨convex_univ, ?_⟩
      intro x hx y hy a b ha hb hab
      by_cases hb0 : b = 0
      · have ha1 : a = 1 := by simpa [hb0] using hab
        subst ha1; subst hb0
        simp
      by_cases hb1 : b = 1
      · have ha0 : a = 0 := by simpa [hb1] using hab
        subst ha0; subst hb1
        simp
      have hb_le1 : b ≤ (1 : NNReal) := by
        -- `b ≤ a + b = 1`
        have : b ≤ a + b := le_add_of_nonneg_left ha
        simpa [hab] using this
      have hb_lt1 : b < 1 := lt_of_le_of_ne hb_le1 hb1
      have ht0 : 0 < (b : Real) := by
        have : (0 : NNReal) < b := lt_of_le_of_ne (by simp) (Ne.symm hb0)
        exact_mod_cast this
      have ht1 : (b : Real) < 1 := by
        exact_mod_cast hb_lt1
      let xR : Fin n → Real := fun i => (x i : Real)
      let yR : Fin n → Real := fun i => (y i : Real)
      have haR : (a : Real) = 1 - (b : Real) := by
        have habR : (a : Real) + (b : Real) = 1 := by exact_mod_cast hab
        nlinarith
      have hzR :
          (fun i => ((a • x + b • y) i : Real)) = (1 - (b : Real)) • xR + (b : Real) • yR := by
        ext i
        simp [xR, yR, haR, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hseg :
          f ((1 - (b : Real)) • xR + (b : Real) • yR) ≤
            ((1 - (b : Real) : Real) : EReal) * f xR + ((b : Real) : EReal) * f yR :=
        hf_seg xR (by simp) yR (by simp) (b : Real) ht0 ht1
      have hx : f xR = (g x : EReal) := by simp [f, xR, Function.nnabs_coe]
      have hy : f yR = (g y : EReal) := by simp [f, yR, Function.nnabs_coe]
      have hz : f ((1 - (b : Real)) • xR + (b : Real) • yR) = (g (a • x + b • y) : EReal) := by
        have : Function.nnabs ((1 - (b : Real)) • xR + (b : Real) • yR) = a • x + b • y := by
          -- rewrite the argument using `hzR.symm`, then use `Function.nnabs_coe`.
          have hzR' :
              (1 - (b : Real)) • xR + (b : Real) • yR =
                (fun i => ((a • x + b • y) i : Real)) := hzR.symm
          simpa [hzR'] using (Function.nnabs_coe (a • x + b • y))
        simp [f, this]
      have hE :
          (g (a • x + b • y) : EReal) ≤
            ((1 - (b : Real) : Real) : EReal) * (g x : EReal) +
              ((b : Real) : EReal) * (g y : EReal) := by
        simpa [hx, hy, hz] using hseg
      have hE' :
          (g (a • x + b • y) : EReal) ≤
            (((1 - (b : Real)) * g x + (b : Real) * g y : Real) : EReal) := by
        -- Expand the `EReal` arithmetic on finite values.
        simpa [EReal.coe_add, EReal.coe_mul, add_assoc, add_left_comm, add_comm, mul_assoc,
          mul_left_comm, mul_comm] using hE
      have hreal : g (a • x + b • y) ≤ (1 - (b : Real)) * g x + (b : Real) * g y :=
        (EReal.coe_le_coe_iff).1 hE'
      have hreal' : g (a • x + b • y) ≤ (a : Real) * g x + (b : Real) * g y := by
        have : (1 - (b : Real)) * g x + (b : Real) * g y = (a : Real) * g x + (b : Real) * g y := by
          simp [haR]
        simpa [this] using hreal
      -- The `NNReal`-scalar action on `Real` is via coercion to `Real`.
      simpa [NNReal.smul_def, smul_eq_mul, add_assoc, add_left_comm, add_comm, mul_assoc,
        mul_left_comm, mul_comm] using hreal'

    -- Monotonicity of `g` from convexity of `f` and sign-symmetry in each coordinate.
    have hg_mono : Monotone g := by
      -- Monotonicity along one coordinate, holding the rest fixed.
      have h_update :
          ∀ (y : Fin n → NNReal) (i : Fin n) (a b : NNReal),
            a ≤ b → g (Function.update y i a) ≤ g (Function.update y i b) := by
        intro y i a b hab
        by_cases habEq : a = b
        · simp [habEq]
        by_cases hb0 : b = 0
        · have ha0 : a = 0 := le_antisymm (by simpa [hb0] using hab) (by simp)
          simp [hb0, ha0]
        have hbpos : 0 < (b : Real) := by
          have : (0 : NNReal) < b := lt_of_le_of_ne (by simp) (Ne.symm hb0)
          exact_mod_cast this
        have hablt : (a : Real) < (b : Real) := by
          have hable : (a : Real) ≤ (b : Real) := by exact_mod_cast hab
          have habne : (a : Real) ≠ (b : Real) := by
            intro hEq
            apply habEq
            ext
            exact hEq
          exact lt_of_le_of_ne hable habne
        let t : Real := ((b : Real) - (a : Real)) / (2 * (b : Real))
        have ht0 : 0 < t := by
          have hnum : 0 < (b : Real) - (a : Real) := sub_pos.2 hablt
          have hden : 0 < 2 * (b : Real) := by nlinarith [hbpos]
          exact div_pos hnum hden
        have ht1 : t < 1 := by
          have ha0 : 0 ≤ (a : Real) := by exact_mod_cast (show (0 : NNReal) ≤ a from by simp)
          have hnum : (b : Real) - (a : Real) < 2 * (b : Real) := by nlinarith [hbpos, ha0]
          have hden : 0 < 2 * (b : Real) := by nlinarith [hbpos]
          exact (div_lt_one hden).2 hnum
        let baseR : Fin n → Real := fun j => (y j : Real)
        let p : Fin n → Real := Function.update baseR i (b : Real)
        let q : Fin n → Real := Function.update baseR i (-(b : Real))
        let r : Fin n → Real := Function.update baseR i (a : Real)
        have hcomb : ((1 - t) • p + t • q : Fin n → Real) = r := by
          ext j
          by_cases hj : j = i
          · subst hj
            simp [p, q, r, t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            field_simp [hb0]
            ring
          · simp [p, q, r, baseR, hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
        have hp : f p = (g (Function.update y i b) : EReal) := by
          have : Function.nnabs p = Function.update y i b := by
            have hp' : p = fun j => ((Function.update y i b) j : Real) := by
              ext j
              by_cases hj : j = i
              · subst hj
                simp [p, baseR]
              · simp [p, baseR, hj]
            simpa [hp'] using (Function.nnabs_coe (Function.update y i b))
          simp [f, this]
        have hq : f q = (g (Function.update y i b) : EReal) := by
          have : Function.nnabs q = Function.update y i b := by
            ext j
            by_cases hj : j = i
            · subst hj
              simp [q, Function.nnabs, abs_neg, abs_of_nonneg hbpos.le]
            · simp [q, baseR, hj, Function.nnabs]
          simp [f, this]
        have hr : f r = (g (Function.update y i a) : EReal) := by
          have : Function.nnabs r = Function.update y i a := by
            have hr' : r = fun j => ((Function.update y i a) j : Real) := by
              ext j
              by_cases hj : j = i
              · subst hj
                simp [r, baseR]
              · simp [r, baseR, hj]
            simpa [hr'] using (Function.nnabs_coe (Function.update y i a))
          simp [f, this]
        have hseg := hf_seg p (by simp) q (by simp) t ht0 ht1
        have hE :
            (g (Function.update y i a) : EReal) ≤
              ((1 - t : Real) : EReal) * (g (Function.update y i b) : EReal) +
                ((t : Real) : EReal) * (g (Function.update y i b) : EReal) := by
          simpa [hcomb, hp, hq, hr] using hseg
        have hE' : (g (Function.update y i a) : EReal) ≤ (g (Function.update y i b) : EReal) := by
          have hRHS :
              ((1 - t : Real) : EReal) * (g (Function.update y i b) : EReal) +
                  ((t : Real) : EReal) * (g (Function.update y i b) : EReal) =
                (g (Function.update y i b) : EReal) := by
            set c : Real := g (Function.update y i b)
            have : ((1 - t) * c + t * c : Real) = c := by ring
            simpa [c, EReal.coe_add, EReal.coe_mul] using congrArg (fun r : Real => (r : EReal)) this
          have hE' := hE
          -- rewrite the right-hand side of `hE` to a single term
          rw [hRHS] at hE'
          exact hE'
        exact (EReal.coe_le_coe_iff).1 hE'

      -- Upgrade to full monotonicity by successive coordinate updates.
      intro y y' hyy'
      let z : Finset (Fin n) → (Fin n → NNReal) := fun s j => if j ∈ s then y' j else y j
      have hz_empty : z ∅ = y := by
        ext j
        simp [z]
      have hz_univ : z Finset.univ = y' := by
        ext j
        simp [z]
      have hmono_s : ∀ s : Finset (Fin n), g y ≤ g (z s) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
            simp [hz_empty]
        | @insert i s hi hs =>
            have hiz : z (insert i s) = Function.update (z s) i (y' i) := by
              ext j
              by_cases hj : j = i
              · subst hj
                simp [z]
              · simp [z, hj]
            have hzi : (z s) i = y i := by
              simp [z, hi]
            have hle_i : (z s) i ≤ y' i := by
              simpa [hzi] using hyy' i
            have hinc : g (z s) ≤ g (z (insert i s)) := by
              simpa [hiz] using h_update (y := z s) (i := i) (a := (z s) i) (b := y' i) hle_i
            exact le_trans hs hinc
      have : g y ≤ g (z Finset.univ) := hmono_s Finset.univ
      simpa [hz_univ] using this

    exact ⟨hg_lsc, hg_conv, ⟨g 0, rfl⟩, hg_mono⟩
  · rintro ⟨hg_lsc, hg_conv, hg0, hg_mono⟩
    -- Lower semicontinuity.
    have hf_lsc_real : LowerSemicontinuous (fun x : Fin n → Real => g (Function.nnabs x)) :=
      hg_lsc.comp Function.continuous_nnabs
    have hf_lsc : LowerSemicontinuous f := by
      simpa [f] using
        lowerSemicontinuous_coe_real_toEReal (h := fun x : Fin n → Real => g (Function.nnabs x))
          hf_lsc_real

    -- Convexity.
    have hf_notbot : ∀ x ∈ (Set.univ : Set (Fin n → Real)), f x ≠ (⊥ : EReal) := by
      intro x hx
      simp [f]
    have hf_convOn :
        ConvexFunctionOn (Set.univ : Set (Fin n → Real)) f := by
      refine
        (convexFunctionOn_iff_segment_inequality (C := (Set.univ : Set (Fin n → Real))) (f := f)
            (hC := convex_univ) (hnotbot := hf_notbot)).2 ?_
      intro x hx y hy t ht0 ht1
      have ht0' : 0 ≤ t := le_of_lt ht0
      have ht1' : 0 ≤ 1 - t := sub_nonneg.2 (le_of_lt ht1)
      let a : NNReal := ⟨1 - t, ht1'⟩
      let b : NNReal := ⟨t, ht0'⟩
      have hab : a + b = 1 := by
        apply NNReal.coe_injective
        change (1 - t) + t = 1
        exact sub_add_cancel 1 t
      let u : Fin n → NNReal := a • Function.nnabs x + b • Function.nnabs y
      have hle_abs : Function.nnabs ((1 - t) • x + t • y) ≤ u := by
        intro i
        have htri :
            |(1 - t) * x i + t * y i| ≤ (1 - t) * |x i| + t * |y i| :=
          abs_combo_le (a := x i) (b := y i) (t := t) ht0' ht1'
        apply (NNReal.coe_le_coe).1
        change |(1 - t) * x i + t * y i| ≤ (1 - t) * |x i| + t * |y i|
        exact htri
      have hmono : g (Function.nnabs ((1 - t) • x + t • y)) ≤ g u := hg_mono hle_abs
      have hconv :
          g u ≤ a • g (Function.nnabs x) + b • g (Function.nnabs y) := by
        have hg_ineq := hg_conv.2
        have :=
          hg_ineq (x := Function.nnabs x) (by simp) (y := Function.nnabs y) (by simp) (a := a) (b := b)
            (by simp) (by simp) hab
        simpa [u] using this
      have hreal :
          g (Function.nnabs ((1 - t) • x + t • y)) ≤ (1 - t) * g (Function.nnabs x) + t * g (Function.nnabs y) := by
        exact le_trans hmono hconv
      have hE :
          (g (Function.nnabs ((1 - t) • x + t • y)) : EReal) ≤
            (((1 - t) * g (Function.nnabs x) + t * g (Function.nnabs y) : Real) : EReal) := by
        exact_mod_cast hreal
      have hE'' :
          (((1 - t) * g (Function.nnabs x) + t * g (Function.nnabs y) : Real) : EReal) =
            ((1 - t : Real) : EReal) * (g (Function.nnabs x) : EReal) +
              ((t : Real) : EReal) * (g (Function.nnabs y) : EReal) := by
        simp [EReal.coe_add, EReal.coe_mul]
      simpa [f, hE''] using hE
    have hf_conv : ConvexFunction f := by simpa [ConvexFunction] using hf_convOn

    -- Properness.
    have hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f := by
      refine ⟨hf_convOn, ?_, ?_⟩
      · rcases hg0 with ⟨c, hc⟩
        refine ⟨(0, c), ?_⟩
        refine And.intro (by trivial) ?_
        have habs0 : Function.nnabs (0 : Fin n → Real) = (0 : Fin n → NNReal) := by
          ext i
          simp [Function.nnabs]
        simp [f, habs0, hc]
      · intro x hx
        simp [f]

    exact ⟨hf_lsc, hf_conv, hf_proper⟩

end ERealConvex

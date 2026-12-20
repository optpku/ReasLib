/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zhiyan Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Coordinate
public import ReasLib.Analysis.FunctionSymmetry.AbsoluteSymmetry
import ReasLib.Analysis.Convex.AbsoluteComposition
import ReasLib.Analysis.Convex.Conjugate.Envelope

/-!
# Monotone conjugacy on the nonnegative orthant

The monotone conjugate uses the dot-product pairing with primal and dual
variables in the nonnegative orthant. Extending a function by composing it
with coordinatewise absolute value transports the monotone conjugate to an
ordinary coordinate Fenchel conjugate. For a real-valued, monotone, lower
semicontinuous convex function on the orthant, the monotone conjugate is
monotone, lower semicontinuous, and convex, and conjugating it again recovers
the original function.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 12.
-/

open scoped Matrix

namespace ERealConvex

/-- Let `g` be a function on the nonnegative orthant `ℝ^n_+`. Its *monotone conjugate*
`g⁺` is defined for `y* ∈ ℝ^n_+` by
`g⁺(y*) = sup_{y ≥ 0} (⟪y, y*⟫ - g y)` using the conditional supremum in `ℝ`. -/
@[expose] public noncomputable def monotoneConjugate (n : Nat) (g : (Fin n → NNReal) → Real) :
    (Fin n → NNReal) → Real :=
  fun yStar =>
    sSup <|
      Set.range fun y : Fin n → NNReal =>
        ((fun i => (y i : Real)) ⬝ᵥ (fun i => (yStar i : Real))) - g y

/-- The monotone conjugate of a real orthant profile formed using the extended-real
supremum of the pairing minus the profile value. It can take the value `⊤`. -/
@[expose] public noncomputable def monotoneConjugateEReal (n : Nat) (g : (Fin n → NNReal) → Real) :
    (Fin n → NNReal) → EReal :=
  fun yStar =>
    sSup <|
      Set.range fun y : Fin n → NNReal =>
        (((fun i => (y i : Real)) ⬝ᵥ (fun i => (yStar i : Real)) : Real) : EReal) - (g y : EReal)

/-- `EReal`-valued monotone conjugate for an `EReal`-valued function on `ℝ^n_+` (modeled as
`Fin n → NNReal`). This version allows the input function to take the value `⊤`, so it can be
iterated. -/
@[expose] public noncomputable def monotoneConjugateExtended (n : Nat) (g : (Fin n → NNReal) → EReal) :
    (Fin n → NNReal) → EReal :=
  fun yStar =>
    sSup <|
      Set.range fun y : Fin n → NNReal =>
        (((fun i => (y i : Real)) ⬝ᵥ (fun i => (yStar i : Real)) : Real) : EReal) - g y

/-- Evaluate the extended-real monotone conjugate as the supremum over the nonnegative orthant. -/
public theorem monotoneConjugateExtended_apply (n : Nat) (g : (Fin n → NNReal) → EReal)
    (yStar : Fin n → NNReal) :
    monotoneConjugateExtended n g yStar =
      sSup (Set.range fun y : Fin n → NNReal =>
        (((fun i => (y i : Real)) ⬝ᵥ (fun i => (yStar i : Real)) : Real) : EReal) - g y) :=
  rfl

/-- Choose signs so that `x ⬝ᵥ xStar` becomes `|x| ⬝ᵥ |xStar|`. -/
private theorem exists_sign_choice_dotProduct_eq (n : Nat) (xStar : Fin n → Real) (y : Fin n → NNReal) :
    ∃ x : Fin n → Real,
      Function.nnabs x = y ∧
        (x ⬝ᵥ xStar : Real) =
          ((fun i => (y i : Real)) ⬝ᵥ (fun i => (Function.nnabs xStar i : Real)) : Real) := by
  classical
  refine ⟨fun i => if 0 ≤ xStar i then (y i : Real) else -(y i : Real), ?_, ?_⟩
  · ext i
    by_cases h : 0 ≤ xStar i
    · simp [h, Function.nnabs]
    · have hy : 0 ≤ (y i : Real) := (y i).property
      simp [h, Function.nnabs, abs_neg, abs_of_nonneg hy]
  · -- dot product identity (termwise)
    simp [dotProduct, Function.nnabs]
    refine Finset.sum_congr rfl ?_
    intro i hi
    by_cases h : 0 ≤ xStar i
    · simp [h, abs_of_nonneg h]
    · have hx : xStar i < 0 := lt_of_not_ge h
      simp [h, abs_of_neg hx]

/-- The Fenchel conjugate of the absolute composition of an extended-real orthant profile
is its monotone conjugate evaluated at the coordinatewise absolute values. -/
public theorem fenchelConjugate_abs_comp_eq_monotoneConjugateExtended
    (n : Nat) (g : (Fin n → NNReal) → EReal) :
    ∀ xStar : Fin n → Real,
      fenchelConjugate (fun x => g (Function.nnabs x)) xStar =
        monotoneConjugateExtended n g (Function.nnabs xStar) := by
  classical
  intro xStar
  unfold fenchelConjugate monotoneConjugateExtended
  refine le_antisymm ?_ ?_
  · -- `≤`: replace `x` by `|x|` in the dot product.
    refine sSup_le ?_
    rintro z ⟨x, rfl⟩
    let y : Fin n → NNReal := Function.nnabs x
    have hdot :
        (x ⬝ᵥ xStar : Real) ≤
          ((fun i => (y i : Real)) ⬝ᵥ (fun i => (Function.nnabs xStar i : Real)) : Real) := by
      classical
      have hterm : ∀ i : Fin n, x i * xStar i ≤ |x i| * |xStar i| := by
        intro i
        have : x i * xStar i ≤ |x i * xStar i| := le_abs_self _
        simpa [abs_mul] using this
      have :
          (∑ i : Fin n, x i * xStar i) ≤ ∑ i : Fin n, |x i| * |xStar i| :=
        Finset.sum_le_sum (fun i _hi => hterm i)
      simpa [dotProduct, y, Function.nnabs] using this
    have hE :
        (((x ⬝ᵥ xStar : Real) : EReal) - g (Function.nnabs x)) ≤
          (((fun i => (y i : Real)) ⬝ᵥ (fun i => (Function.nnabs xStar i : Real)) : Real) : EReal) -
            g y := by
      have : ((x ⬝ᵥ xStar : Real) : EReal) ≤
          (((fun i => (y i : Real)) ⬝ᵥ (fun i => (Function.nnabs xStar i : Real)) : Real) : EReal) := by
        exact_mod_cast hdot
      exact EReal.sub_le_sub this le_rfl
    exact le_trans hE (le_sSup ⟨y, rfl⟩)
  · -- `≥`: choose signs so the dot product becomes `⟪y, |xStar|⟫`.
    refine sSup_le ?_
    rintro z ⟨y, rfl⟩
    rcases exists_sign_choice_dotProduct_eq (n := n) (xStar := xStar) (y := y) with ⟨x, hxabs, hxdot⟩
    have : (((x ⬝ᵥ xStar : Real) : EReal) - g (Function.nnabs x)) ≤
        sSup (Set.range fun x : Fin n → Real => ((x ⬝ᵥ xStar : Real) : EReal) - g (Function.nnabs x)) :=
      le_sSup ⟨x, rfl⟩
    simpa [hxabs, hxdot] using this

/-- The Fenchel conjugate of `f(x) = g(abs x)` is
`f*(x*) = g⁺(abs x*)`, where `g⁺` is the `EReal`-valued monotone conjugate (here
`g⁺ = monotoneConjugateEReal n g`). -/
public theorem fenchelConjugate_abs_comp_eq_monotoneConjugate (n : Nat) (g : (Fin n → NNReal) → Real) :
    let f : (Fin n → Real) → EReal := fun x => (g (Function.nnabs x) : EReal)
    ∀ xStar : Fin n → Real,
      fenchelConjugate f xStar = monotoneConjugateEReal n g (Function.nnabs xStar) := by
  exact fenchelConjugate_abs_comp_eq_monotoneConjugateExtended n (fun y => (g y : EReal))

/-- The extended-real monotone conjugate of a real-valued, monotone, lower semicontinuous
convex function on the nonnegative orthant that is finite at zero is monotone, lower
semicontinuous, convex in the stated extended-real sense, and finite at zero. Its monotone
conjugate recovers the original function pointwise as an extended-real function. -/
public theorem monotoneConjugate_properties_and_biconjugate (n : Nat) (g : (Fin n → NNReal) → Real)
    (hg_mono : Monotone g) (hg_lsc : LowerSemicontinuous g)
    (hg_convex : ConvexOn NNReal (Set.univ : Set (Fin n → NNReal)) g) (hg0 : ∃ c : Real, g 0 = c) :
    let gPlus : (Fin n → NNReal) → EReal := ERealConvex.monotoneConjugateEReal n g
    (Monotone gPlus ∧ LowerSemicontinuous gPlus ∧
        (∀ x y : Fin n → NNReal, ∀ a b : NNReal, a + b = 1 →
          gPlus (a • x + b • y) ≤ ((a : Real) : EReal) * gPlus x + ((b : Real) : EReal) * gPlus y) ∧
          ∃ c : Real, gPlus 0 = (c : EReal)) ∧
      monotoneConjugateExtended n gPlus = fun y => (g y : EReal) := by
  classical
  intro gPlus
  let f : (Fin n → Real) → EReal := fun x => (g (Function.nnabs x) : EReal)
  have hconj (xStar : Fin n → Real) :
      fenchelConjugate f xStar = gPlus (Function.nnabs xStar) :=
    fenchelConjugate_abs_comp_eq_monotoneConjugateExtended n (fun y => (g y : EReal)) xStar
  have hrestrict (y : Fin n → NNReal) :
      fenchelConjugate f (fun i => (y i : Real)) = gPlus y := by
    rw [hconj, Function.nnabs_coe]

  -- The dot product is monotone in its second argument on the orthant.
  have hmono : Monotone gPlus := by
    intro yStar yStar' hyStar
    refine sSup_le ?_
    rintro z ⟨y, rfl⟩
    have hdot :
        ((fun i => (y i : Real)) ⬝ᵥ (fun i => (yStar i : Real)) : Real) ≤
          ((fun i => (y i : Real)) ⬝ᵥ (fun i => (yStar' i : Real)) : Real) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hyStar i)) (y i).property
    exact (EReal.sub_le_sub (EReal.coe_le_coe_iff.mpr hdot) le_rfl).trans
      (le_sSup ⟨y, rfl⟩)

  -- Restrict the lower semicontinuity and segment inequality of the Fenchel conjugate.
  have hfStar := fenchelConjugate_closedConvex n f
  have hlsc : LowerSemicontinuous gPlus := by
    have hcomp : LowerSemicontinuous
        (fun y : Fin n → NNReal => fenchelConjugate f (fun i => (y i : Real))) :=
      hfStar.1.comp Function.continuous_coe_nnreal
    simpa only [hrestrict] using hcomp
  have hconv :
      ∀ x y : Fin n → NNReal, ∀ a b : NNReal, a + b = 1 →
        gPlus (a • x + b • y) ≤ ((a : Real) : EReal) * gPlus x + ((b : Real) : EReal) * gPlus y := by
    intro x y a b hab
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by simpa [hb0] using hab
      simp [ha1, hb0]
    by_cases hb1 : b = 1
    · have ha0 : a = 0 := by simpa [hb1] using hab
      simp [ha0, hb1]
    have hb_le1 : b ≤ 1 := hab ▸ le_add_of_nonneg_left zero_le
    have hb_pos : (0 : Real) < b := by exact_mod_cast (lt_of_le_of_ne zero_le (Ne.symm hb0))
    have hb_lt1 : (b : Real) < 1 := by exact_mod_cast (lt_of_le_of_ne hb_le1 hb1)
    have habR : (a : Real) + (b : Real) = 1 := by exact_mod_cast hab
    have haR : 1 - (b : Real) = (a : Real) := (eq_sub_iff_add_eq.mpr habR).symm
    have hf_ne_top : ∃ x : Fin n → Real, f x ≠ ⊤ := ⟨0, by simp [f]⟩
    have hseg :=
      (convexFunctionOn_iff_segment_inequality (C := Set.univ) convex_univ
        (fun p _ => fenchelConjugate_ne_bot_of_exists_ne_top n f hf_ne_top p)).mp hfStar.2
        (fun i => (x i : Real)) (Set.mem_univ _) (fun i => (y i : Real)) (Set.mem_univ _)
        (b : Real) hb_pos hb_lt1
    have hcomb :
        (1 - (b : Real)) • (fun i => (x i : Real)) + (b : Real) • (fun i => (y i : Real)) =
          (fun i => ((a • x + b • y) i : Real)) := by
      funext i
      simp [haR, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hcomb] at hseg
    simpa only [haR, hrestrict] using hseg

  -- The term at zero attains the supremum defining the conjugate at zero.
  have hzero : ∃ c : Real, gPlus 0 = (c : EReal) := by
    rcases hg0 with ⟨c, hc⟩
    refine ⟨-c, le_antisymm (sSup_le ?_) ?_⟩
    · rintro z ⟨y, rfl⟩
      have hy : (c : EReal) ≤ (g y : EReal) :=
        EReal.coe_le_coe_iff.mpr (hc ▸ hg_mono (show 0 ≤ y from fun i => zero_le))
      simpa [dotProduct] using EReal.sub_le_sub (le_refl (0 : EReal)) hy
    · have hterm :
          (((fun i : Fin n => ((0 : Fin n → NNReal) i : Real)) ⬝ᵥ
              (fun i => ((0 : Fin n → NNReal) i : Real)) : Real) : EReal) -
            (g 0 : EReal) ≤ gPlus 0 := le_sSup ⟨0, rfl⟩
      simpa [dotProduct, hc] using hterm

  refine ⟨⟨hmono, hlsc, hconv, hzero⟩, ?_⟩
  -- Apply the absolute-composition identity again to the extended-real conjugate.
  have hf := (closedProperConvex_abs_comp_iff n g).mpr ⟨hg_lsc, hg_convex, hg0, hg_mono⟩
  have hbiconj : fenchelConjugate (fenchelConjugate f) = f :=
    fenchelConjugate_biconjugate_eq_of_closedConvex n f hf.1 hf.2.1 (fun x => by simp [f])
  funext y
  have hsecond :=
    fenchelConjugate_abs_comp_eq_monotoneConjugateExtended n gPlus (fun i => (y i : Real))
  rw [← funext hconj, hbiconj, Function.nnabs_coe] at hsecond
  simpa only [f, Function.nnabs_coe] using hsecond.symm

end ERealConvex

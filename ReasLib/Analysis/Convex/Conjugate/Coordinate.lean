/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zhiyan Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.Convex.FunctionClosure
public import ReasLib.Analysis.Convex.FunctionOn
public import Mathlib.LinearAlgebra.Matrix.Dual
import ReasLib.Analysis.Convex.AffineFunction
import ReasLib.Analysis.Convex.Function.Pointwise
import ReasLib.Data.EReal.Infimum
import ReasLib.LinearAlgebra.Matrix.DotProduct
import ReasLib.Order.CompleteLattice.Neg

/-!
# Fenchel conjugation on real coordinate spaces

The Fenchel conjugate of an extended-real function on `Fin n → ℝ` is the
supremum of the dot-product pairing minus the function value. Coordinate
conjugation and biconjugation agree with their algebraic-dual counterparts
under the dot-product identification.

The conjugate is closed and convex and reverses pointwise order. Bounding its
value at a given dual vector is equivalent to finding an affine minorant
with that slope. The module also gives a Fenchel–Young bound and computes
the conjugate of constant infinite functions.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 12.
-/

@[expose] public section

open scoped Matrix

namespace ERealConvex

/-- The Fenchel conjugate of an extended-real function on a finite real
coordinate space. -/
noncomputable abbrev fenchelConjugate {n : ℕ} (φ : (Fin n → ℝ) → EReal)
    (p : Fin n → ℝ) : EReal :=
  sSup (Set.range (fun x : Fin n → ℝ => ((x ⬝ᵥ p : ℝ) : EReal) - φ x))

/-- Evaluation of the Fenchel conjugate as a supremum of affine differences. -/
theorem fenchelConjugate_apply {n : ℕ} (φ : (Fin n → ℝ) → EReal)
    (p : Fin n → ℝ) :
    fenchelConjugate φ p =
      sSup {r | ∃ x : Fin n → ℝ,
        r = ((dotProduct x p : ℝ) : EReal) - φ x} := by
  change sSup (Set.range (fun x : Fin n → ℝ => ((dotProduct x p : ℝ) : EReal) - φ x)) = _
  congr 1
  ext r
  exact exists_congr fun _ => eq_comm

/-- The Fenchel biconjugate of an extended-real function. -/
noncomputable def fenchelBiconjugate {n : ℕ} (φ : (Fin n → ℝ) → EReal) :
    (Fin n → ℝ) → EReal :=
  fenchelConjugate (fenchelConjugate φ)

/-- Evaluation of the Fenchel biconjugate by two successive conjugations. -/
theorem fenchelBiconjugate_apply {n : ℕ} (φ : (Fin n → ℝ) → EReal)
    (x : Fin n → ℝ) :
    fenchelBiconjugate φ x = fenchelConjugate (fenchelConjugate φ) x := by
  -- Unfolding only the outer biconjugate gives the successive conjugations.
  rfl

/-- The coordinate Fenchel conjugate at `p` equals the algebraic-dual conjugate at the
linear functional given by dot product with `p`. -/
theorem fenchelConjugate_eq_conjugate_function {n : ℕ} (φ : (Fin n → ℝ) → EReal)
    (p : Fin n → ℝ) :
    fenchelConjugate φ p = conjugate_function φ (dotProductEquiv ℝ (Fin n) p) := by
  rw [fenchelConjugate_apply, conjugate_function_apply]
  congr 1
  ext r
  change (∃ x : Fin n → ℝ, r = ((dotProduct x p : ℝ) : EReal) - φ x) ↔
    ∃ x : Fin n → ℝ, ((dotProduct p x : ℝ) : EReal) - φ x = r
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [dotProduct_comm p x, ← hx]⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [dotProduct_comm x p, hx]⟩

/-- For any extended-real function `f` on the real line, the Fenchel conjugate of its
pullback to a singleton coordinate space equals the scalar conjugate at the sole
dual coordinate `y 0`. -/
theorem fenchelConjugate_fin_one_eq_primal (f : ℝ → EReal) (y : Fin 1 → ℝ) :
    fenchelConjugate (fun x : Fin 1 → ℝ => f (x 0)) y =
      conjugate_function_primal f (y 0) := by
  rw [conjugate_function_primal_real_apply]
  change sSup (Set.range (fun x : Fin 1 → ℝ => ((x ⬝ᵥ y : ℝ) : EReal) - f (x 0))) = _
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x 0, by simpa only [dotProduct, Fin.sum_univ_one] using hx⟩
  · rintro ⟨t, ht⟩
    exact ⟨fun _ => t, by simpa only [dotProduct, Fin.sum_univ_one] using ht⟩

/-- The coordinate Fenchel biconjugate agrees at each coordinate vector with the
algebraic-dual biconjugate defined using double-dual evaluation. -/
theorem fenchelBiconjugate_eq_biconjugate_function {n : ℕ} (φ : (Fin n → ℝ) → EReal)
    (x : Fin n → ℝ) :
    fenchelBiconjugate φ x = biconjugate_function φ x := by
  rw [fenchelBiconjugate_apply, fenchelConjugate_apply, biconjugate_function_apply]
  congr 1
  ext r
  change (∃ p : Fin n → ℝ, r = ((dotProduct p x : ℝ) : EReal) - fenchelConjugate φ p) ↔
    ∃ y : Module.Dual ℝ (Fin n → ℝ), (y x : EReal) - conjugate_function φ y = r
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨dotProductEquiv ℝ (Fin n) p, ?_⟩
    change ((dotProduct p x : ℝ) : EReal) - conjugate_function φ (dotProductEquiv ℝ (Fin n) p) = r
    rw [← fenchelConjugate_eq_conjugate_function, ← hp]
  · rintro ⟨y, hy⟩
    obtain ⟨p, rfl⟩ := (dotProductEquiv ℝ (Fin n)).surjective y
    refine ⟨p, ?_⟩
    rw [fenchelConjugate_eq_conjugate_function]
    exact hy.symm

/-- The biconjugate lies below any finite upper bound for the original value. -/
lemma fenchelBiconjugate_le_of_le {m : ℕ} {φ : (Fin m → ℝ) → EReal}
    {x : Fin m → ℝ} {c : ℝ} (h : φ x ≤ (c : EReal)) :
    ERealConvex.fenchelBiconjugate φ x ≤ (c : EReal) := by
  rw [fenchelBiconjugate_eq_biconjugate_function]
  exact (biconjugate_function_apply_le φ x).trans h

end ERealConvex

/-- Fenchel conjugation reverses the pointwise order on extended-real functions. -/
theorem fenchelConjugate_antitone (n : Nat) :
    Antitone (fun f : (Fin n → Real) → EReal => ERealConvex.fenchelConjugate f) := by
  intro f₁ f₂ hf xStar
  unfold ERealConvex.fenchelConjugate
  refine sSup_le ?_
  rintro y ⟨x, rfl⟩
  have hx :
      ((x ⬝ᵥ xStar : Real) : EReal) - f₂ x ≤ ((x ⬝ᵥ xStar : Real) : EReal) - f₁ x :=
    EReal.sub_le_sub le_rfl (hf x)
  exact le_trans hx (le_sSup ⟨x, rfl⟩)

/-- The coordinate Fenchel conjugate is the indexed supremum of the dot-product differences. -/
lemma fenchelConjugate_eq_iSup (n : Nat) (f : (Fin n → Real) → EReal) (xStar : Fin n → Real) :
    ERealConvex.fenchelConjugate f xStar =
      iSup (fun x : Fin n → Real => ((x ⬝ᵥ xStar : Real) : EReal) - f x) := by
  exact sSup_range

/-- The coordinate Fenchel conjugate is the negative infimum of the function values
minus their real dot-product pairings. -/
theorem ERealConvex.fenchelConjugate_eq_neg_iInf {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (p : Fin n → ℝ) :
    ERealConvex.fenchelConjugate f p =
      -(⨅ x : Fin n → ℝ, f x - ((x ⬝ᵥ p : ℝ) : EReal)) := by
  rw [fenchelConjugate_eq_iSup]
  refine (iSup_congr fun x => ?_).trans (EReal.negOrderIso.map_iInf _).symm
  change ((x ⬝ᵥ p : ℝ) : EReal) - f x = -(f x - ((x ⬝ᵥ p : ℝ) : EReal))
  rw [EReal.neg_sub (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)),
    sub_eq_add_neg, add_comm]

/-- The infimum of a reflected, translated coordinate function plus a linear
pairing is the pairing at the translation minus the Fenchel conjugate. -/
theorem ERealConvex.iInf_translate_add_dotProduct {n : ℕ}
    (g : (Fin n → ℝ) → EReal) (x p : Fin n → ℝ) :
    (⨅ y : Fin n → ℝ, g (x - y) + ((y ⬝ᵥ p : ℝ) : EReal)) =
      ((x ⬝ᵥ p : ℝ) : EReal) - ERealConvex.fenchelConjugate g p := by
  let e : (Fin n → ℝ) ≃ (Fin n → ℝ) :=
    { toFun := fun y => x - y
      invFun := fun z => x - z
      left_inv := sub_sub_cancel x
      right_inv := sub_sub_cancel x }
  calc
    (⨅ y : Fin n → ℝ, g (x - y) + ((y ⬝ᵥ p : ℝ) : EReal)) =
        (⨅ z : Fin n → ℝ, (g z - ((z ⬝ᵥ p : ℝ) : EReal)) + ((x ⬝ᵥ p : ℝ) : EReal)) := by
      refine Equiv.iInf_congr e ?_
      intro y
      symm
      change g (x - y) + ((y ⬝ᵥ p : ℝ) : EReal) =
        (g (x - y) - (((x - y) ⬝ᵥ p : ℝ) : EReal)) + ((x ⬝ᵥ p : ℝ) : EReal)
      have hDot : (y ⬝ᵥ p : ℝ) = -((x - y) ⬝ᵥ p : ℝ) + (x ⬝ᵥ p : ℝ) := by
        rw [sub_dotProduct]
        ring
      conv_lhs => rw [hDot]
      simp only [EReal.coe_add, EReal.coe_neg, sub_eq_add_neg, add_assoc]
    _ = _ := by
      rw [← iInf_add_real_eq, ERealConvex.fenchelConjugate_eq_neg_iInf]
      simp [sub_eq_add_neg, add_comm]

/-- `f*(b) ≤ μ` iff the affine function `x ↦ ⟪x,b⟫ - μ` is pointwise below `f`. -/
lemma fenchelConjugate_le_coe_iff_affine_le (n : Nat) (f : (Fin n → Real) → EReal)
    (b : Fin n → Real) (μ : Real) :
    ERealConvex.fenchelConjugate f b ≤ (μ : EReal) ↔
      ∀ x : Fin n → Real, ((x ⬝ᵥ b - μ : Real) : EReal) ≤ f x := by
  constructor
  · intro h x
    have hx' :
        ((x ⬝ᵥ b : Real) : EReal) - f x ≤ (μ : EReal) := by
      have hxle : ((x ⬝ᵥ b : Real) : EReal) - f x ≤ ERealConvex.fenchelConjugate f b := by
        unfold ERealConvex.fenchelConjugate
        exact le_sSup ⟨x, rfl⟩
      exact le_trans hxle h
    have h1 : f x ≠ (⊥ : EReal) ∨ (μ : EReal) ≠ ⊤ := Or.inr (by simp)
    have h2 : f x ≠ (⊤ : EReal) ∨ (μ : EReal) ≠ ⊥ := Or.inr (by simp)
    have hx'' : ((x ⬝ᵥ b : Real) : EReal) ≤ (μ : EReal) + f x :=
      (EReal.sub_le_iff_le_add h1 h2).1 hx'
    have hx''' : ((x ⬝ᵥ b : Real) : EReal) ≤ f x + (μ : EReal) := by
      simpa [add_comm, add_left_comm, add_assoc] using hx''
    have h3 : (μ : EReal) ≠ ⊥ ∨ f x ≠ (⊤ : EReal) := Or.inl (by simp)
    have h4 : (μ : EReal) ≠ ⊤ ∨ f x ≠ (⊥ : EReal) := Or.inl (by simp)
    have : ((x ⬝ᵥ b : Real) : EReal) - (μ : EReal) ≤ f x :=
      (EReal.sub_le_iff_le_add h3 h4).2 hx'''
    simpa using this
  · intro h
    unfold ERealConvex.fenchelConjugate
    refine sSup_le ?_
    rintro y ⟨x, rfl⟩
    have hx : ((x ⬝ᵥ b : Real) : EReal) - (μ : EReal) ≤ f x := by
      simpa using h x
    have h3 : (μ : EReal) ≠ ⊥ ∨ f x ≠ (⊤ : EReal) := Or.inl (by simp)
    have h4 : (μ : EReal) ≠ ⊤ ∨ f x ≠ (⊥ : EReal) := Or.inl (by simp)
    have hx' : ((x ⬝ᵥ b : Real) : EReal) ≤ f x + (μ : EReal) :=
      (EReal.sub_le_iff_le_add h3 h4).1 hx
    have hx'' : ((x ⬝ᵥ b : Real) : EReal) ≤ (μ : EReal) + f x := by
      simpa [add_comm, add_left_comm, add_assoc] using hx'
    have h1 : f x ≠ (⊥ : EReal) ∨ (μ : EReal) ≠ ⊤ := Or.inr (by simp)
    have h2 : f x ≠ (⊤ : EReal) ∨ (μ : EReal) ≠ ⊥ := Or.inr (by simp)
    exact (EReal.sub_le_iff_le_add h1 h2).2 hx''

/-- The Fenchel conjugate of any extended-real function on a finite real coordinate space
is closed and convex. -/
theorem ERealConvex.isClosedConvex_fenchelConjugate {n : Nat} (f : (Fin n → Real) → EReal) :
    ERealFunction.ClosedConvexFunction (ERealConvex.fenchelConjugate f) := by
  classical
  -- View `fenchelConjugate` as an `iSup` of closed convex functions.
  let g : (Fin n → Real) → (Fin n → Real) → EReal :=
    fun x xStar => ((x ⬝ᵥ xStar : Real) : EReal) - f x
  have hg_closed : ∀ x : Fin n → Real, ERealFunction.ClosedConvexFunction (g x) := by
    intro x
    have hlsc : LowerSemicontinuous (g x) := by
      simpa [g] using (continuous_dotProduct_const x).lowerSemicontinuous_coe_ereal_sub_const (f x)
    -- Convexity: either the function is constant `⊤`/`⊥`, or it is a finite affine function.
    by_cases htop : f x = ⊤
    · have hconst : g x = fun _ : Fin n → Real => (⊥ : EReal) := by
        funext xStar
        simp [g, htop]
      have hconv : ConvexFunction (g x) := by
        -- epigraph of `⊥` is `univ`
        unfold ConvexFunction ConvexFunctionOn
        have hep :
            epigraph (Set.univ : Set (Fin n → Real)) (g x) =
              (Set.univ : Set ((Fin n → Real) × Real)) := by
          ext p
          constructor
          · intro _hp
            exact Set.mem_univ _
          · intro _hp
            refine ⟨trivial, ?_⟩
            simp [hconst]
        simpa [hep] using (convex_univ : Convex ℝ (Set.univ : Set ((Fin n → Real) × Real)))
      exact ⟨hconv, hlsc⟩
    by_cases hbot : f x = ⊥
    · have hconst : g x = fun _ : Fin n → Real => (⊤ : EReal) := by
        funext xStar
        simp [g, hbot]
      have hconv : ConvexFunction (g x) := by
        -- epigraph of `⊤` is `∅`
        unfold ConvexFunction ConvexFunctionOn
        have hep :
            epigraph (Set.univ : Set (Fin n → Real)) (g x) = (∅ : Set ((Fin n → Real) × Real)) := by
          ext p
          constructor
          · intro hp
            have hle : (g x) p.1 ≤ (p.2 : EReal) := hp.2
            have hle' := hle
            simp [hconst] at hle'
          · intro hp
            cases hp
        simpa [hep] using (convex_empty : Convex ℝ (∅ : Set ((Fin n → Real) × Real)))
      exact ⟨hconv, hlsc⟩
    · -- Finite case: `f x` is a real, so `g x` is affine hence convex.
      have hx_ne_top : f x ≠ ⊤ := htop
      have hx_ne_bot : f x ≠ ⊥ := hbot
      set r : Real := (f x).toReal
      have hr : f x = (r : EReal) := by
        simpa [r] using (EReal.coe_toReal (x := f x) hx_ne_top hx_ne_bot).symm
      have haff :
          AffineFunctionOn (Set.univ : Set (Fin n → Real))
            (fun xStar : Fin n → Real =>
              ((Finset.univ.sum (fun i => xStar i * x i) + (-r) : Real) : EReal)) := by
        simpa using affineFunctionOn_univ_inner_add_const (a := x) (α := -r)
      have hconvOn :
          ConvexFunctionOn (Set.univ : Set (Fin n → Real)) (g x) := by
        -- Rewrite `g x` into the standard affine normal form.
        have hg :
            g x =
              (fun xStar : Fin n → Real =>
                ((Finset.univ.sum (fun i => xStar i * x i) + (-r) : Real) : EReal)) := by
          funext xStar
          have hdot : x ⬝ᵥ xStar = Finset.univ.sum (fun i : Fin n => xStar i * x i) := by
            classical
            simp [dotProduct, mul_comm]
          -- Convert to `EReal` and subtract the real constant.
          simp [g, hr, hdot, sub_eq_add_neg, add_comm]
        simpa [hg] using haff.2.1
      have hconv : ConvexFunction (g x) := by
        simpa [ConvexFunction] using hconvOn
      exact ⟨hconv, hlsc⟩
  have hSup : ERealFunction.ClosedConvexFunction (fun xStar : Fin n → Real => iSup (fun x : Fin n → Real => g x xStar)) :=
    closedConvexFunction_iSup_of_closed (f := g) hg_closed
  have hEq :
      (fun xStar : Fin n → Real => iSup (fun x : Fin n → Real => g x xStar)) =
        ERealConvex.fenchelConjugate f := by
    funext xStar
    simp [g, fenchelConjugate_eq_iSup]
  have hClosed : ERealFunction.ClosedConvexFunction (ERealConvex.fenchelConjugate f) := by
    simpa [hEq] using hSup
  exact hClosed

/-- The Fenchel conjugate is always closed and convex. -/
lemma fenchelConjugate_closedConvex (n : Nat) (f : (Fin n → Real) → EReal) :
    LowerSemicontinuous (ERealConvex.fenchelConjugate f) ∧ ConvexFunction (ERealConvex.fenchelConjugate f) := by
  have hClosed := ERealConvex.isClosedConvex_fenchelConjugate f
  exact ⟨hClosed.2, hClosed.1⟩

/-- The constant function on `ℝ^n` with value `-∞`. -/
noncomputable def constNegInf (n : Nat) : (Fin n → Real) → EReal :=
  fun _ => (⊥ : EReal)

/-- The constant function on `ℝ^n` with value `+∞`. -/
noncomputable def constPosInf (n : Nat) : (Fin n → Real) → EReal :=
  fun _ => (⊤ : EReal)

/-- The Fenchel conjugate of the constant `-∞` function is pointwise `+∞`. -/
lemma fenchelConjugate_constNegInf_apply (n : Nat) (xStar : Fin n → Real) :
    ERealConvex.fenchelConjugate (constNegInf n) xStar = (⊤ : EReal) := by
  classical
  simp [ERealConvex.fenchelConjugate, constNegInf]

/-- The Fenchel conjugate of the constant `+∞` function is pointwise `-∞`. -/
lemma fenchelConjugate_constPosInf_apply (n : Nat) (xStar : Fin n → Real) :
    ERealConvex.fenchelConjugate (constPosInf n) xStar = (⊥ : EReal) := by
  classical
  simp [ERealConvex.fenchelConjugate, constPosInf]

/-- For `f_{-∞}` the constant function `x ↦ -∞` on `ℝ^n`, its Fenchel conjugate is `f_{+∞}`. -/
theorem fenchelConjugate_constNegInf (n : Nat) :
    ERealConvex.fenchelConjugate (constNegInf n) = constPosInf n := by
  ext xStar
  simpa [constPosInf] using fenchelConjugate_constNegInf_apply n xStar

/-- For `f_{+∞}` the constant function `x ↦ +∞` on `ℝ^n`, its Fenchel conjugate is `f_{-∞}`. -/
theorem fenchelConjugate_constPosInf (n : Nat) :
    ERealConvex.fenchelConjugate (constPosInf n) = constNegInf n := by
  ext xStar
  simpa [constNegInf] using fenchelConjugate_constPosInf_apply n xStar

/-- For `g(x)=f(x)` on `A` and `g(x)=⊤` outside, `g*` is the supremum over `A`. -/
lemma fenchelConjugate_if_eq_sSup_image (n : Nat) (f : (Fin n → Real) → EReal) (A : Set (Fin n → Real)) :
    ∀ xStar : Fin n → Real,
      ERealConvex.fenchelConjugate (fun x : Fin n → Real => by
        classical
        exact if x ∈ A then f x else ⊤) xStar =
        sSup ((fun x : Fin n → Real => ((x ⬝ᵥ xStar : Real) : EReal) - f x) '' A) := by
  intro xStar
  classical
  let g : (Fin n → Real) → EReal := fun x => if x ∈ A then f x else ⊤
  change ERealConvex.fenchelConjugate g xStar =
      sSup ((fun x : Fin n → Real => ((x ⬝ᵥ xStar : Real) : EReal) - f x) '' A)
  unfold ERealConvex.fenchelConjugate
  apply le_antisymm
  · refine sSup_le ?_
    rintro y ⟨x, rfl⟩
    by_cases hx : x ∈ A
    · -- Use the corresponding element in the image over `A`.
      have hy : ((x ⬝ᵥ xStar : Real) : EReal) - f x ∈
          (fun x : Fin n → Real => ((x ⬝ᵥ xStar : Real) : EReal) - f x) '' A :=
        ⟨x, hx, rfl⟩
      simpa [g, hx] using le_sSup hy
    · -- Outside `A` the summand is `⊥`.
      simp [g, hx]
  · refine sSup_le ?_
    rintro y ⟨x, hxA, rfl⟩
    have hy :
        ((x ⬝ᵥ xStar : Real) : EReal) - g x ∈
          Set.range (fun x : Fin n → Real => ((x ⬝ᵥ xStar : Real) : EReal) - g x) :=
      ⟨x, rfl⟩
    have : ((x ⬝ᵥ xStar : Real) : EReal) - g x = ((x ⬝ᵥ xStar : Real) : EReal) - f x := by
      simp [g, hxA]
    simpa [this] using le_sSup hy

/-- If `f` takes a value other than `⊤` at some point, its conjugate never takes the
value `⊥`. A bottom-valued witness contributes `⊤` to the conjugate supremum. -/
lemma fenchelConjugate_ne_bot_of_exists_ne_top (n : Nat) (f : (Fin n → Real) → EReal)
    (h : ∃ x0 : Fin n → Real, f x0 ≠ (⊤ : EReal)) :
    ∀ y : Fin n → Real, ERealConvex.fenchelConjugate f y ≠ (⊥ : EReal) := by
  classical
  rcases h with ⟨x0, hx0⟩
  intro y
  unfold ERealConvex.fenchelConjugate
  -- Exhibit a point in the range which is strictly above `⊥`.
  have hmem :
      ((x0 ⬝ᵥ y : Real) : EReal) - f x0 ∈
        Set.range (fun x : Fin n → Real => ((x ⬝ᵥ y : Real) : EReal) - f x) :=
    ⟨x0, rfl⟩
  have hle_sSup :
      ((x0 ⬝ᵥ y : Real) : EReal) - f x0 ≤
        sSup (Set.range (fun x : Fin n → Real => ((x ⬝ᵥ y : Real) : EReal) - f x)) :=
    le_sSup hmem
  have hterm_ne_bot : ((x0 ⬝ᵥ y : Real) : EReal) - f x0 ≠ (⊥ : EReal) := by
    by_cases hxbot : f x0 = (⊥ : EReal)
    · simp [hxbot]
    · set r : Real := (f x0).toReal
      have hfr : f x0 = (r : EReal) := by
        simpa [r] using (EReal.coe_toReal (x := f x0) hx0 hxbot).symm
      -- Subtracting a real from a real stays real, hence not `⊥`.
      have hreal : (((x0 ⬝ᵥ y) - r : Real) : EReal) ≠ (⊥ : EReal) := by
        simpa using (EReal.coe_ne_bot ((x0 ⬝ᵥ y) - r))
      have hcoe :
          (((x0 ⬝ᵥ y) - r : Real) : EReal) =
            ((x0 ⬝ᵥ y : Real) : EReal) - (r : EReal) := by
        exact (EReal.coe_sub (x0 ⬝ᵥ y) r)
      have : ((x0 ⬝ᵥ y : Real) : EReal) - (r : EReal) ≠ (⊥ : EReal) := by
        intro hbot
        have : (((x0 ⬝ᵥ y) - r : Real) : EReal) = (⊥ : EReal) := by
          simpa [hcoe] using hbot
        exact hreal this
      simpa [hfr] using this
  -- If the supremum were `⊥`, it would force the exhibited term to be `≤ ⊥`, contradiction.
  intro hsup
  have hle_bot : ((x0 ⬝ᵥ y : Real) : EReal) - f x0 ≤ (⊥ : EReal) := by
    simpa [hsup] using hle_sSup
  have hlt : (⊥ : EReal) < ((x0 ⬝ᵥ y : Real) : EReal) - f x0 :=
    bot_lt_iff_ne_bot.2 hterm_ne_bot
  have : (⊥ : EReal) < (⊥ : EReal) := lt_of_lt_of_le hlt hle_bot
  exact (lt_irrefl _ this).elim

/-- The value of the Fenchel conjugate at `0` is the negative of the infimum of `f`. -/
lemma fenchelConjugate_zero_eq_neg_iInf (n : Nat) (f : (Fin n → Real) → EReal) :
    ERealConvex.fenchelConjugate f 0 = - (iInf fun x : Fin n → Real => f x) := by
  simpa using ERealConvex.fenchelConjugate_eq_neg_iInf f 0

/-- Nonnegativity and `f 0 = 0` force the Fenchel conjugate to vanish at `0`. -/
lemma ERealConvex.fenchelConjugate_zero_of_nonneg_zero {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf0 : f 0 = 0) : ERealConvex.fenchelConjugate f 0 = 0 := by
  have h0le : (0 : EReal) ≤ iInf fun x : Fin n → ℝ => f x := by
    refine le_iInf ?_
    intro x
    exact hf_nonneg x
  have hle0 : (iInf fun x : Fin n → ℝ => f x) ≤ (0 : EReal) := by
    simpa [hf0] using (iInf_le (fun x : Fin n → ℝ => f x) (0 : Fin n → ℝ))
  have hInf : (iInf fun x : Fin n → ℝ => f x) = (0 : EReal) := le_antisymm hle0 h0le
  simpa [hInf] using (fenchelConjugate_zero_eq_neg_iInf n f)

/-- If `f` is even, then its Fenchel conjugate `f*` is even. -/
lemma ERealConvex.fenchelConjugate_even_of_even (n : Nat) {f : (Fin n → Real) → EReal}
    (hf : Function.Even f) : Function.Even (ERealConvex.fenchelConjugate f) := by
  intro xStar
  -- Rewrite `f* (-x*)` as an `iSup`, then reindex by `x ↦ -x`.
  calc
    ERealConvex.fenchelConjugate f (-xStar) =
        iSup (fun x : Fin n → Real => ((x ⬝ᵥ (-xStar) : Real) : EReal) - f x) := by
          simp [fenchelConjugate_eq_iSup]
    _ =
        iSup (fun x : Fin n → Real => ((((-x) ⬝ᵥ (-xStar) : Real) : EReal) - f (-x))) := by
          symm
          exact (iSup_comp_neg (g := fun x : Fin n → Real => ((x ⬝ᵥ (-xStar) : Real) : EReal) - f x))
    _ =
        iSup (fun x : Fin n → Real => ((x ⬝ᵥ xStar : Real) : EReal) - f x) := by
          refine iSup_congr fun x => ?_
          -- First simplify the dot product, then use evenness of `f`.
          have hx : f (-x) = f x := hf x
          simpa [neg_dotProduct_neg] using congrArg (fun t => ((x ⬝ᵥ xStar : Real) : EReal) - t) hx
    _ = ERealConvex.fenchelConjugate f xStar := by
          simp [fenchelConjugate_eq_iSup]

/-- The Fenchel conjugate of a function vanishing at zero is nonnegative. -/
lemma fenchelConjugate_nonneg_of_nonneg_zero {n : ℕ} (f : (Fin n → ℝ) → EReal) (hf0 : f 0 = 0) :
    ∀ y : Fin n → ℝ, (0 : EReal) ≤ ERealConvex.fenchelConjugate f y := by
  intro y
  unfold ERealConvex.fenchelConjugate
  have hmem :
      (0 : EReal) ∈
        Set.range (fun x : Fin n → ℝ => ((x ⬝ᵥ y : ℝ) : EReal) - f x) := by
    refine ⟨0, ?_⟩
    simp [hf0]
  exact le_sSup hmem

/-- Fenchel–Young bounds the dot product by the sum of a nonnegative function
vanishing at zero and its Fenchel conjugate, including infinite function values. -/
lemma dotProduct_le_add_fenchelConjugate {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf0 : f 0 = 0) :
    ∀ x y : Fin n → ℝ,
      ((x ⬝ᵥ y : ℝ) : EReal) ≤ f x + ERealConvex.fenchelConjugate f y := by
  intro x y
  have hsub : ((x ⬝ᵥ y : ℝ) : EReal) - f x ≤ ERealConvex.fenchelConjugate f y := by
    unfold ERealConvex.fenchelConjugate
    exact le_sSup ⟨x, rfl⟩
  have hbot_lt_zero : (⊥ : EReal) < 0 := EReal.bot_lt_coe (0 : ℝ)
  have hxbot : f x ≠ (⊥ : EReal) := ne_bot_of_gt (hbot_lt_zero.trans_le (hf_nonneg x))
  have hstar_ne_bot : ERealConvex.fenchelConjugate f y ≠ (⊥ : EReal) :=
    ne_bot_of_gt (hbot_lt_zero.trans_le (fenchelConjugate_nonneg_of_nonneg_zero f hf0 y))
  have hle : ((x ⬝ᵥ y : ℝ) : EReal) ≤ ERealConvex.fenchelConjugate f y + f x :=
    (EReal.sub_le_iff_le_add (Or.inl hxbot) (Or.inr hstar_ne_bot)).1 hsub
  simpa only [add_comm] using hle

/-- Coercing the real representative of a proper Fenchel conjugate with full
effective domain back to `EReal` recovers the conjugate. -/
theorem ERealConvex.coe_toReal_fenchelConjugate
    {n : ℕ} (F : (Fin n → ℝ) → EReal)
    (hdomStar : effectiveDomain (Set.univ : Set (Fin n → ℝ))
      (ERealConvex.fenchelConjugate F) = Set.univ)
    (hproperStar : ProperConvexFunctionOn Set.univ (ERealConvex.fenchelConjugate F)) :
    (fun xStar => ((ERealConvex.fenchelConjugate F xStar).toReal : EReal)) =
      ERealConvex.fenchelConjugate F := by
  funext xStar
  have hxDom : xStar ∈ effectiveDomain Set.univ (ERealConvex.fenchelConjugate F) := by
    rw [hdomStar]
    exact Set.mem_univ _
  rw [effectiveDomain_eq] at hxDom
  exact EReal.coe_toReal (lt_top_iff_ne_top.mp hxDom.2) (hproperStar.2.2 xStar (Set.mem_univ _))

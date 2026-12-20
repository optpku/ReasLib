/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Siyuan Shao, Yunxi Duan, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.Conjugate.Indicator
public import ReasLib.Analysis.Convex.Conjugate.Scaling
public import ReasLib.Analysis.Convex.FunctionClosure
import ReasLib.Analysis.Convex.FunctionClosure.RelativeInterior
import ReasLib.Analysis.Convex.AffineMinorant.Proper
import ReasLib.Analysis.Convex.Sublevel
import ReasLib.Analysis.Convex.Sublinear.EReal
import ReasLib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Positive homogeneity and coordinate support functions

A closed proper convex function on a finite real coordinate space takes only
zero and positive infinity exactly when its Fenchel conjugate is positively
homogeneous. The module characterizes support functions of nonempty convex
sets and of bounded convex sets, and recovers a closed supporting set as
the zero sublevel of the conjugate. It also represents the closed convex
envelope of a positively homogeneous convex function as a support function.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 13.
-/

public section

open scoped Matrix

namespace ERealConvex

/-- A closed proper convex function is `0`/`⊤`-valued iff its Fenchel conjugate is positively
homogeneous. -/
lemma only_zero_top_iff_conjugate_posHom {n : Nat}
    (f : (Fin n → Real) → EReal) (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    (∀ x : Fin n → Real, f x = 0 ∨ f x = ⊤) ↔ PositivelyHomogeneous (fenchelConjugate f) := by
  classical
  have hconvStar : ConvexFunctionOn (Set.univ : Set (Fin n → Real)) (fenchelConjugate f) := by
    have : ConvexFunction (fenchelConjugate f) := (fenchelConjugate_closedConvex n (f := f)).2
    simpa [ConvexFunction] using this
  constructor
  · intro hzeroTop
    have hscale : ∀ lam : Real, 0 < lam → rightScalarMultiple (fenchelConjugate f) lam = fenchelConjugate f := by
      intro lam hlam
      have hmul : (fun x => ((lam : Real) : EReal) * f x) = f := by
        funext x
        rcases hzeroTop x with hx | hx
        · simp [hx]
        · simp [hx, EReal.coe_mul_top_of_pos hlam]
      calc
        rightScalarMultiple (fenchelConjugate f) lam =
            fenchelConjugate (fun x => ((lam : Real) : EReal) * f x) := by
              symm
              exact (fenchelConjugate_mul_eq_rightScalarMultiple (n := n) (f := f) (lam := lam) hlam)
        _ = fenchelConjugate f := by simp [hmul]
    exact
      (positivelyHomogeneous_iff_rightScalarMultiple_eq (n := n) (f := fenchelConjugate f) hconvStar).2
        hscale
  · intro hpos
    have hscale :
        ∀ lam : Real, 0 < lam → rightScalarMultiple (fenchelConjugate f) lam = fenchelConjugate f :=
      (positivelyHomogeneous_iff_rightScalarMultiple_eq (n := n) (f := fenchelConjugate f) hconvStar).1 hpos
    have hclEq : clConv n f = f :=
      clConv_eq_of_closedProperConvex (n := n) (f := f) hf_closed.2 hf_proper
    intro x
    have hx_ne_bot : f x ≠ (⊥ : EReal) := hf_proper.2.2 x (by simp)
    -- First show `f x ≤ (lam : EReal) * f x` for all `lam > 0`.
    have hle : ∀ lam : Real, 0 < lam → f x ≤ ((lam : Real) : EReal) * f x := by
      intro lam hlam
      have hconj :
          fenchelConjugate (fun y => ((lam : Real) : EReal) * f y) = fenchelConjugate f := by
        calc
          fenchelConjugate (fun y => ((lam : Real) : EReal) * f y) =
              rightScalarMultiple (fenchelConjugate f) lam :=
            fenchelConjugate_mul_eq_rightScalarMultiple (n := n) (f := f) (lam := lam) hlam
          _ = fenchelConjugate f := hscale lam hlam
      have hcl :
          clConv n (fun y => ((lam : Real) : EReal) * f y) = f := by
        have hbi :=
          congrArg (fun g => fenchelConjugate g) hconj
        have : clConv n (fun y => ((lam : Real) : EReal) * f y) = clConv n f := by
          simpa [fenchelConjugate_biconjugate_eq_clConv (n := n) (f := fun y => ((lam : Real) : EReal) * f y),
            fenchelConjugate_biconjugate_eq_clConv (n := n) (f := f)] using hbi
        simpa [hclEq] using this
      -- Now use `clConv ≤` scaled function.
      have : clConv n (fun y => ((lam : Real) : EReal) * f y) x ≤ ((lam : Real) : EReal) * f x :=
        clConv_le (n := n) (f := fun y => ((lam : Real) : EReal) * f y) x
      simpa [hcl] using this
    -- Deduce `f x` is `0` or `⊤` by case analysis on `f x`.
    cases hx : f x using EReal.rec with
    | bot =>
        exact (hx_ne_bot hx).elim
    | top =>
        exact Or.inr rfl
    | coe r =>
        have hle₂ : ((r : Real) : EReal) ≤ ((2 : Real) : EReal) * ((r : Real) : EReal) := by
          simpa [hx] using hle 2 (by norm_num)
        have hle_half :
            ((r : Real) : EReal) ≤ ((1 / 2 : Real) : EReal) * ((r : Real) : EReal) := by
          simpa [hx] using hle (1 / 2) (by norm_num)
        have hle₂' : r ≤ 2 * r := by
          have : ((r : Real) : EReal) ≤ ((2 * r : Real) : EReal) := by
            simpa [EReal.coe_mul, mul_assoc] using hle₂
          exact (EReal.coe_le_coe_iff.1 this)
        have hle_half' : r ≤ (1 / 2 : Real) * r := by
          have : ((r : Real) : EReal) ≤ (((1 / 2 : Real) * r : Real) : EReal) := by
            simpa [EReal.coe_mul, mul_assoc] using hle_half
          exact (EReal.coe_le_coe_iff.1 this)
        have hr0 : r = 0 := by linarith
        left
        simp [hr0]

/-- An extended-real function on `ℝ^n` is the support function of a nonempty convex set
if and only if it is closed, proper, convex, and positively homogeneous. -/
theorem exists_coordinate_support_iff {n : Nat}
    (f : (Fin n → Real) → EReal) :
    (∃ C : Set (Fin n → Real), Set.Nonempty C ∧ Convex ℝ C ∧ f = SupportFunction.coordinate C) ↔
      (ERealFunction.ClosedConvexFunction f ∧
        ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f ∧ PositivelyHomogeneous f) := by
  classical
  constructor
  · rintro ⟨C, hCne, hCconv, rfl⟩
    have hindConv : ConvexFunction (extendedIndicator C) := by
      change Convex ℝ (epigraph Set.univ (extendedIndicator C))
      rw [epigraph_univ_eq_realEpigraph]
      exact (extendedIndicator_convex_real_epigraph_iff_convex C).2 hCconv
    have hindConvOn : ConvexFunctionOn (Set.univ : Set (Fin n → Real)) (extendedIndicator C) := by
      simpa [ConvexFunction] using hindConv
    have hproper_ind : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (extendedIndicator C) := by
      refine ⟨hindConvOn, ?_, ?_⟩
      · rcases hCne with ⟨x0, hx0C⟩
        refine ⟨(x0, 0), ?_⟩
        exact (mem_epigraph_univ_iff (f := extendedIndicator C)).2 (by simp [extendedIndicator_of_mem hx0C])
      · intro x hxuniv
        by_cases hxC : x ∈ C
        · simp [extendedIndicator_of_mem hxC]
        · simp [extendedIndicator_of_not_mem hxC]
    have h12 :=
      fenchelConjugate_closedConvex_proper_iff_and_biconjugate (n := n) (f := extendedIndicator C)
        hindConv
    have hclosed_conv : ERealFunction.ClosedConvexFunction (SupportFunction.coordinate C) := by
      have hEq := fenchelConjugate_extendedIndicator_eq_coordinate (C := C)
      refine ⟨?_, ?_⟩
      · -- convexity
        have : ConvexFunction (fenchelConjugate (extendedIndicator C)) := h12.1.2
        simpa [hEq] using this
      · -- lower semicontinuity
        have : LowerSemicontinuous (fenchelConjugate (extendedIndicator C)) := h12.1.1
        simpa [hEq] using this
    have hproper :
        ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (SupportFunction.coordinate C) := by
      have hEq := fenchelConjugate_extendedIndicator_eq_coordinate (C := C)
      have hproperStar :
          ProperConvexFunctionOn (Set.univ : Set (Fin n → Real))
            (fenchelConjugate (extendedIndicator C)) := (h12.2.1).2 hproper_ind
      simpa [hEq] using hproperStar
    -- Positive homogeneity via the `0/⊤`-valued closure of the indicator function.
    set g : (Fin n → Real) → EReal := clConv n (extendedIndicator C)
    have hg_closed : ERealFunction.ClosedConvexFunction g := by
      have hgdef : g = fenchelConjugate (fenchelConjugate (extendedIndicator C)) := by
        symm
        simpa [g] using
          (fenchelConjugate_biconjugate_eq_clConv n (f := extendedIndicator C))
      have hcc := fenchelConjugate_closedConvex (n := n) (f := fenchelConjugate (extendedIndicator C))
      refine ⟨?_, ?_⟩
      · simpa [hgdef] using hcc.2
      · simpa [hgdef] using hcc.1
    have hg_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) g := by
      -- Properness is preserved under taking Fenchel conjugates.
      have hproperStar : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real))
            (fenchelConjugate (extendedIndicator C)) := (h12.2.1).2 hproper_ind
      have hgdef : g = fenchelConjugate (fenchelConjugate (extendedIndicator C)) := by
        symm
        simpa [g] using
          (fenchelConjugate_biconjugate_eq_clConv n (f := extendedIndicator C))
      have : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real))
            (fenchelConjugate (fenchelConjugate (extendedIndicator C))) :=
        proper_fenchelConjugate_of_proper (n := n) (f := fenchelConjugate (extendedIndicator C)) hproperStar
      simpa [hgdef] using this
    have hzeroTop_g : ∀ x : Fin n → Real, g x = 0 ∨ g x = ⊤ := by
      intro x
      -- `g` is an indicator function of `closure C`.
      have hg : g = extendedIndicator (closure C) :=
        clConv_extendedIndicator C hCconv
      by_cases hxcl : x ∈ closure C
      · simp [hg, extendedIndicator_of_mem hxcl]
      · simp [hg, extendedIndicator_of_not_mem hxcl]
    have hpos :
        PositivelyHomogeneous (SupportFunction.coordinate C) := by
      have hEqConj :
          fenchelConjugate g = SupportFunction.coordinate C := by
        -- `g` is a closure of the indicator, so it has the same conjugate.
        have hcl : fenchelConjugate g = fenchelConjugate (extendedIndicator C) := by
          simpa [g] using (fenchelConjugate_clConv_eq n (f := extendedIndicator C))
        simpa [fenchelConjugate_extendedIndicator_eq_coordinate (C := C)] using hcl
      have hpos_conj : PositivelyHomogeneous (fenchelConjugate g) :=
        (only_zero_top_iff_conjugate_posHom (n := n) (f := g) hg_closed hg_proper).1
          hzeroTop_g
      simpa [hEqConj] using hpos_conj
    exact ⟨hclosed_conv, hproper, hpos⟩
  · rintro ⟨hf_closed, hf_proper, hf_pos⟩
    -- Let `g := f*`.
    set g : (Fin n → Real) → EReal := fenchelConjugate f
    have hf_conv : ConvexFunction f := hf_closed.1
    have h12 :=
      fenchelConjugate_closedConvex_proper_iff_and_biconjugate (n := n) (f := f) hf_conv
    have hg_closed : ERealFunction.ClosedConvexFunction g := by
      refine ⟨?_, ?_⟩
      · simpa [g] using h12.1.2
      · simpa [g] using h12.1.1
    have hg_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) g := by
      -- Properness is preserved by Fenchel conjugation.
      have : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) g ↔
          ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f := by
        simpa [g] using h12.2.1
      exact this.2 hf_proper
    have hg_conj_eq : fenchelConjugate g = f := by
      have hclEq : clConv n f = f :=
        clConv_eq_of_closedProperConvex (n := n) (f := f) hf_closed.2 hf_proper
      have : fenchelConjugate (fenchelConjugate f) = clConv n f := h12.2.2.2
      simpa [g, hclEq] using this
    have hzeroTop_g : ∀ x : Fin n → Real, g x = 0 ∨ g x = ⊤ := by
      have hpos_conj : PositivelyHomogeneous (fenchelConjugate g) := by simpa [hg_conj_eq] using hf_pos
      exact
        (only_zero_top_iff_conjugate_posHom (n := n) (f := g) hg_closed hg_proper).2
          hpos_conj
    -- Identify `g` as an indicator function of a nonempty convex set.
    set C : Set (Fin n → Real) := {x : Fin n → Real | g x ≤ (0 : EReal)}
    have hg_indicator : g = extendedIndicator C :=
      eq_extendedIndicator_zeroSublevel_of_only_zero_top (g := g) hzeroTop_g
    have hCconv : Convex ℝ C := by
      have : ConvexFunction g := hg_closed.1
      simpa [C] using (convexFunction_level_sets_convex (f := g) this (0 : EReal)).2
    have hCne : Set.Nonempty C := by
      rcases hg_proper.2.1 with ⟨p, hp⟩
      rcases hp with ⟨_hp1, hp2⟩
      refine ⟨p.1, ?_⟩
      -- `g p.1` is not `⊤`, so it must be `0`.
      have hlt : g p.1 < (⊤ : EReal) := lt_of_le_of_lt hp2 (by simp)
      have hne_top : g p.1 ≠ (⊤ : EReal) := ne_of_lt hlt
      rcases hzeroTop_g p.1 with hp0 | hptop
      · simp [C, hp0]
      · exact (hne_top hptop).elim
    -- Conclude `f` is the support function of `C`.
    refine ⟨C, hCne, hCconv, ?_⟩
    have : fenchelConjugate g = SupportFunction.coordinate C := by
      -- Use `g = extendedIndicator C`.
      simpa [hg_indicator] using
        (fenchelConjugate_extendedIndicator_eq_coordinate (C := C))
    -- `fenchelConjugate g = f`.
    calc
      f = fenchelConjugate g := hg_conj_eq.symm
      _ = SupportFunction.coordinate C := this

/-- An extended-real function on a finite real coordinate space is the support function
of a nonempty bounded convex set if and only if it is convex, positively homogeneous,
and finite everywhere. -/
theorem exists_bounded_coordinate_support_iff {n : ℕ} (f : (Fin n → ℝ) → EReal) :
    (∃ C : Set (Fin n → ℝ),
      C.Nonempty ∧ Convex ℝ C ∧ Bornology.IsBounded C ∧ f = SupportFunction.coordinate C) ↔
    (ConvexFunction f ∧ PositivelyHomogeneous f ∧ ∀ x, f x ≠ ⊤ ∧ f x ≠ ⊥) := by
  constructor
  · rintro ⟨C, hne, hconv, hbounded, rfl⟩
    have h := (exists_coordinate_support_iff (SupportFunction.coordinate C)).1
      ⟨C, hne, hconv, rfl⟩
    exact ⟨h.1.1, h.2.2, fun p =>
      ⟨SupportFunction.coordinate_ne_top_of_isBounded hbounded p,
        SupportFunction.coordinate_ne_bot_of_nonempty hne p⟩⟩
  · rintro ⟨hconv, hpos, hfinite⟩
    have h := ERealFunction.closedProper_of_convex_finite hconv hfinite
    obtain ⟨C, hne, hCconv, heq⟩ := (exists_coordinate_support_iff f).2 ⟨h.1, h.2, hpos⟩
    exact ⟨C, hne, hCconv, SupportFunction.isBounded_of_coordinate_finite (heq ▸ hfinite), heq⟩

/-- The set `{xStar | ∀ x, ⟪x, xStar⟫ ≤ f x}` is the `0`-sublevel set of the Fenchel conjugate
`f*`. -/
lemma supportingSet_eq_conjugate_zeroSublevel {n : Nat}
    (f : (Fin n → Real) → EReal) :
    {xStar : Fin n → Real |
        ∀ x : Fin n → Real, ((dotProduct x xStar : Real) : EReal) ≤ f x} =
      {xStar : Fin n → Real | fenchelConjugate f xStar ≤ (0 : EReal)} := by
  classical
  ext xStar
  constructor
  · intro h
    refine (fenchelConjugate_le_coe_iff_affine_le n (f := f) (b := xStar) (μ := 0)).2 ?_
    intro x
    simpa [sub_zero] using h x
  · intro h
    have hAff :=
      (fenchelConjugate_le_coe_iff_affine_le n (f := f) (b := xStar) (μ := 0)).1 h
    intro x
    simpa [sub_zero] using hAff x

/-- If a positively homogeneous function satisfies `f x < ⟪x, xStar⟫` at some point,
its conjugate at `xStar` is `⊤`. -/
lemma conjugate_eq_top_of_exists_pairing_gt {n : Nat}
    (f : (Fin n → Real) → EReal) (hpos : PositivelyHomogeneous f) (xStar : Fin n → Real)
    (hx : ∃ x : Fin n → Real, f x < ((dotProduct x xStar : Real) : EReal)) :
    fenchelConjugate f xStar = (⊤ : EReal) := by
  classical
  rcases hx with ⟨x0, hx0⟩
  refine (EReal.eq_top_iff_forall_lt _).2 ?_
  intro μ
  -- Split on whether `f x0` is `⊥` or a real value.
  cases hfx0 : f x0 using EReal.rec with
  | bot =>
      have hterm_top :
          ((dotProduct x0 xStar : Real) : EReal) - f x0 = (⊤ : EReal) := by
        simp [hfx0, sub_eq_add_neg]
      have hxmem :
          ((⊤ : EReal)) ∈ Set.range (fun x : Fin n → Real =>
              ((x ⬝ᵥ xStar : Real) : EReal) - f x) := by
        refine ⟨x0, ?_⟩
        simpa [dotProduct, hterm_top]
      have hle : (⊤ : EReal) ≤ fenchelConjugate f xStar := by
        unfold fenchelConjugate
        exact le_sSup hxmem
      have : (μ : EReal) < (⊤ : EReal) := by simp
      exact lt_of_lt_of_le this hle
  | top =>
      -- Contradiction: `f x0 = ⊤` cannot be strictly less than a finite dot product.
      exfalso
      rw [hfx0] at hx0
      exact
        (not_lt_of_ge (le_top : ((dotProduct x0 xStar : Real) : EReal) ≤ (⊤ : EReal))) hx0
  | coe r =>
      have hr_lt : r < dotProduct x0 xStar := by
        have : ((r : Real) : EReal) < ((dotProduct x0 xStar : Real) : EReal) := by
          simpa [hfx0] using hx0
        exact (EReal.coe_lt_coe_iff.1 this)
      set d : Real := dotProduct x0 xStar - r
      have hd_pos : 0 < d := sub_pos.2 hr_lt
      have hd_ne : d ≠ 0 := ne_of_gt hd_pos
      set t : Real := (|μ| + 1) / d
      have ht_pos : 0 < t := by
        have hnum : 0 < |μ| + 1 := by
          have habs : 0 ≤ |μ| := abs_nonneg μ
          linarith
        exact div_pos hnum hd_pos
      -- Compute the scaled term and compare it with `μ`.
      have ht_mul : t * d = |μ| + 1 := by
        dsimp [t]
        simpa using (div_mul_cancel₀ (a := (|μ| + 1)) (b := d) hd_ne)
      have hμ_lt : μ < |μ| + 1 := by
        have habs : μ ≤ |μ| := le_abs_self μ
        linarith
      have hμ_lt' : (μ : EReal) < ((|μ| + 1 : Real) : EReal) :=
        (EReal.coe_lt_coe_iff).2 hμ_lt
      have hterm :
          ((dotProduct (t • x0) xStar : Real) : EReal) - f (t • x0) =
            ((|μ| + 1 : Real) : EReal) := by
        have hfscale : f (t • x0) = ((t : Real) : EReal) * ((r : Real) : EReal) := by
          simpa only [EReal.real_smul_def, hfx0] using (hpos.map_smul_of_pos ht_pos x0)
        have hdot : dotProduct (t • x0) xStar = t * dotProduct x0 xStar := by
          simp [smul_eq_mul]
        have hreal :
            t * dotProduct x0 xStar - t * r = t * d := by
          dsimp [d]
          ring
        calc
          ((dotProduct (t • x0) xStar : Real) : EReal) - f (t • x0)
              = ((t * dotProduct x0 xStar : Real) : EReal) - ((t * r : Real) : EReal) := by
                  simp [hdot, hfscale, EReal.coe_mul]
          _ = ((t * dotProduct x0 xStar - t * r : Real) : EReal) := by
                  simp
          _ = ((t * d : Real) : EReal) := by simp [hreal]
          _ = ((|μ| + 1 : Real) : EReal) := by simp [ht_mul]
      have hμlt_term :
          (μ : EReal) < ((dotProduct (t • x0) xStar : Real) : EReal) - f (t • x0) := by
        exact lt_of_lt_of_eq hμ_lt' hterm.symm
      have hxmem :
          (((dotProduct (t • x0) xStar : Real) : EReal) - f (t • x0)) ∈
            Set.range (fun x : Fin n → Real => ((x ⬝ᵥ xStar : Real) : EReal) - f x) := by
        refine ⟨t • x0, ?_⟩
        simp [dotProduct_comm]
      have hle :
          ((dotProduct (t • x0) xStar : Real) : EReal) - f (t • x0) ≤ fenchelConjugate f xStar := by
        unfold fenchelConjugate
        exact le_sSup hxmem
      exact lt_of_lt_of_le hμlt_term hle

/-- If a positively homogeneous function is not identically `⊤` and satisfies
`⟪x, xStar⟫ ≤ f x` for all `x`, its conjugate at `xStar` is zero. -/
lemma conjugate_eq_zero_of_forall_pairing_le {n : Nat}
    (f : (Fin n → Real) → EReal) (hpos : PositivelyHomogeneous f)
    (hnotTop : ¬ (∀ x : Fin n → Real, f x = ⊤)) (xStar : Fin n → Real)
    (hx : ∀ x : Fin n → Real, ((dotProduct x xStar : Real) : EReal) ≤ f x) :
    fenchelConjugate f xStar = (0 : EReal) := by
  classical
  -- First, `f*(xStar) ≤ 0` from the affine-minorant characterization (μ = 0).
  have hle0 : fenchelConjugate f xStar ≤ (0 : EReal) := by
    refine (fenchelConjugate_le_coe_iff_affine_le n (f := f) (b := xStar) (μ := 0)).2 ?_
    intro x
    simpa [sub_zero] using hx x
  -- Choose a point where `f` is not `⊤`; under `hx` this value must be a real number.
  rcases not_forall.1 hnotTop with ⟨x0, hx0_ne_top⟩
  have hx0_ne_bot : f x0 ≠ (⊥ : EReal) := by
    intro hbot
    have : ((dotProduct x0 xStar : Real) : EReal) ≤ (⊥ : EReal) := by simpa [hbot] using hx x0
    have hne : ((dotProduct x0 xStar : Real) : EReal) ≠ (⊥ : EReal) :=
      EReal.coe_ne_bot (dotProduct x0 xStar)
    exact hne ((le_bot_iff).1 this)
  -- Reduce to the case `f x0 = r`.
  cases hfx0 : f x0 using EReal.rec with
  | bot => exact (hx0_ne_bot hfx0).elim
  | top => exact (hx0_ne_top hfx0).elim
  | coe r =>
      -- Use order characterization against all real bounds.
      refine (EReal.eq_of_forall_le_coe_iff (a := fenchelConjugate f xStar) (b := (0 : EReal)) ?_)
      intro μ
      constructor
      · intro hμ
        -- If `μ < 0`, we show `μ < f*(xStar)` by scaling `x0` down, contradicting `f*(xStar) ≤ μ`.
        by_contra hμ0
        have hμ0' : ¬ 0 ≤ μ := by
          intro h
          apply hμ0
          exact_mod_cast h
        have hμlt0 : μ < 0 := lt_of_not_ge hμ0'
        -- Let `d = ⟪x0, xStar⟫ - r ≤ 0`.
        set d : Real := dotProduct x0 xStar - r
        have hd_le0 : d ≤ 0 := sub_nonpos.2 (EReal.coe_le_coe_iff.1 (by simpa [hfx0] using hx x0))
        have hμlt : (μ : EReal) < fenchelConjugate f xStar := by
          by_cases hd0 : d = 0
          · -- Then the term at `x0` is `0`, hence `μ < 0 ≤ f*(xStar)`.
            have hd0' : dotProduct x0 xStar = r := by
              have : dotProduct x0 xStar - r = 0 := by
                simpa [d] using hd0
              linarith
            have hterm0 : ((dotProduct x0 xStar : Real) : EReal) - f x0 = (0 : EReal) := by
              calc
                ((dotProduct x0 xStar : Real) : EReal) - f x0 =
                    ((dotProduct x0 xStar - r : Real) : EReal) := by
                      simp [hfx0]
                _ = (0 : EReal) := by simp [hd0']
            have hxmem :
                ((0 : EReal)) ∈ Set.range (fun x : Fin n → Real =>
                    ((x ⬝ᵥ xStar : Real) : EReal) - f x) := by
              refine ⟨x0, ?_⟩
              simpa [dotProduct, hterm0]
            have hle : (0 : EReal) ≤ fenchelConjugate f xStar := by
              unfold fenchelConjugate
              exact le_sSup hxmem
            have : (μ : EReal) < (0 : EReal) := by
              exact (EReal.coe_lt_coe_iff).2 hμlt0
            exact lt_of_lt_of_le this hle
          · -- If `d < 0`, pick a small `t > 0` so that `μ < t*d`.
            have hd_lt0 : d < 0 := lt_of_le_of_ne hd_le0 hd0
            -- `t := (μ / d) / 2` gives `t*d = μ/2 > μ`.
            set t : Real := (μ / d) / 2
            have ht_pos : 0 < t := by
              have hquot : 0 < μ / d := div_pos_of_neg_of_neg hμlt0 hd_lt0
              have : (0 : Real) < (2 : Real) := by norm_num
              exact div_pos hquot this
            have hμltμhalf : μ < μ / 2 := by linarith
            have hterm :
                ((dotProduct (t • x0) xStar : Real) : EReal) - f (t • x0) =
                  ((μ / 2 : Real) : EReal) := by
              have hfscale : f (t • x0) = ((t : Real) : EReal) * ((r : Real) : EReal) := by
                simpa only [EReal.real_smul_def, hfx0] using (hpos.map_smul_of_pos ht_pos x0)
              have hdot : dotProduct (t • x0) xStar = t * dotProduct x0 xStar := by
                simp [smul_eq_mul]
              have ht_mul : t * d = μ / 2 := by
                dsimp [t]
                field_simp [hd0]
              have hreal :
                  t * dotProduct x0 xStar - t * r = t * d := by
                dsimp [d]
                ring
              calc
                ((dotProduct (t • x0) xStar : Real) : EReal) - f (t • x0)
                    = ((t * dotProduct x0 xStar : Real) : EReal) - ((t * r : Real) : EReal) := by
                        simp [hdot, hfscale, EReal.coe_mul]
                _ = ((t * dotProduct x0 xStar - t * r : Real) : EReal) := by
                        simp
                _ = ((t * d : Real) : EReal) := by simp [hreal]
                _ = ((μ / 2 : Real) : EReal) := by simp [ht_mul]
            have hμlt_term : (μ : EReal) < ((dotProduct (t • x0) xStar : Real) : EReal) - f (t • x0) := by
              have : (μ : EReal) < ((μ / 2 : Real) : EReal) := (EReal.coe_lt_coe_iff).2 hμltμhalf
              exact lt_of_lt_of_eq this hterm.symm
            have hxmem :
                (((dotProduct (t • x0) xStar : Real) : EReal) - f (t • x0)) ∈
                  Set.range (fun x : Fin n → Real => ((x ⬝ᵥ xStar : Real) : EReal) - f x) := by
              refine ⟨t • x0, ?_⟩
              simp [dotProduct_comm]
            have hle :
                ((dotProduct (t • x0) xStar : Real) : EReal) - f (t • x0) ≤
                    fenchelConjugate f xStar := by
              unfold fenchelConjugate
              exact le_sSup hxmem
            exact lt_of_lt_of_le hμlt_term hle
        exact (not_lt_of_ge hμ hμlt)
      · intro hμ0
        -- If `0 ≤ μ`, then `f*(xStar) ≤ 0 ≤ μ`.
        have h0leμ : (0 : EReal) ≤ (μ : EReal) := by exact_mod_cast hμ0
        exact le_trans hle0 h0leμ

/-- Let `f` be a positively homogeneous convex function which is not identically
`⊤` (`+∞`). Its affine envelope `clConv n f` is the support function of the closed
convex set

`C = { xStar | ∀ x, ⟪x, xStar⟫ ≤ f x }`. -/
theorem clConv_eq_coordinate_support_of_posHom {n : Nat}
    (f : (Fin n → Real) → EReal) (hpos : PositivelyHomogeneous f) (_hconv : ConvexFunction f)
    (hnotTop : ¬ (∀ x : Fin n → Real, f x = ⊤)) :
    ∃ C : Set (Fin n → Real),
      IsClosed C ∧ Convex ℝ C ∧
        clConv n f = SupportFunction.coordinate C ∧
          C =
            {xStar : Fin n → Real |
              ∀ x : Fin n → Real, ((dotProduct x xStar : Real) : EReal) ≤ f x} := by
  classical
  -- Define the polar set `C` from the supporting inequalities.
  let C : Set (Fin n → Real) :=
    {xStar : Fin n → Real | ∀ x : Fin n → Real, ((dotProduct x xStar : Real) : EReal) ≤ f x}
  have hCeq :
      C = {xStar : Fin n → Real | fenchelConjugate f xStar ≤ (0 : EReal)} := by
    simpa [C] using (supportingSet_eq_conjugate_zeroSublevel (n := n) f)
  -- Closedness and convexity of `C` follow from lower semicontinuity/convexity of the conjugate.
  set g : (Fin n → Real) → EReal := fenchelConjugate f
  have hg_lsc : LowerSemicontinuous g := (fenchelConjugate_closedConvex n (f := f)).1
  have hg_conv : ConvexFunction g := (fenchelConjugate_closedConvex n (f := f)).2
  have hCclosed : IsClosed C := by
    have hclosed_pre : IsClosed (g ⁻¹' Set.Iic (0 : EReal)) :=
      hg_lsc.isClosed_preimage (y := (0 : EReal))
    -- Rewrite the preimage as the comprehension defining `C`.
    have : IsClosed {xStar : Fin n → Real | g xStar ≤ (0 : EReal)} := by
      simpa [Set.preimage, Set.mem_Iic] using hclosed_pre
    simpa [hCeq, g] using this
  have hCconv : Convex ℝ C := by
    have : Convex ℝ {xStar : Fin n → Real | g xStar ≤ (0 : EReal)} := by
      simpa using (convexFunction_level_sets_convex (f := g) hg_conv (0 : EReal)).2
    simpa [hCeq, g] using this
  -- Identify `g = f*` as an indicator function of `C`.
  have hzeroTop : ∀ xStar : Fin n → Real, g xStar = 0 ∨ g xStar = ⊤ := by
    intro xStar
    by_cases hxC :
        ∀ x : Fin n → Real, ((dotProduct x xStar : Real) : EReal) ≤ f x
    · left
      simpa [g] using
        conjugate_eq_zero_of_forall_pairing_le (n := n) (f := f) hpos hnotTop xStar hxC
    · right
      rcases not_forall.1 hxC with ⟨x, hx⟩
      have hxlt : f x < ((dotProduct x xStar : Real) : EReal) := lt_of_not_ge hx
      simpa [g] using
        conjugate_eq_top_of_exists_pairing_gt (n := n) (f := f) hpos xStar ⟨x, hxlt⟩
  have hg_indicator :
      g = extendedIndicator C := by
    -- `g` is a `0/⊤`-valued function, hence an indicator of its `0`-sublevel.
    have hg0 :
        g = extendedIndicator {xStar : Fin n → Real | g xStar ≤ (0 : EReal)} :=
      eq_extendedIndicator_zeroSublevel_of_only_zero_top (g := g) hzeroTop
    simpa [hCeq, g] using hg0
  -- Conclude `clConv f = (f*)* = δ^*(·|C)`.
  refine ⟨C, hCclosed, hCconv, ?_, rfl⟩
  calc
    clConv n f = fenchelConjugate (fenchelConjugate f) := by
      symm
      simpa using (fenchelConjugate_biconjugate_eq_clConv n (f := f))
    _ = fenchelConjugate (extendedIndicator C) := by
      -- Rewrite `f*` as an indicator.
      simpa [g] using congrArg (fun h => fenchelConjugate h) hg_indicator
    _ = SupportFunction.coordinate C := by
      simpa using (fenchelConjugate_extendedIndicator_eq_coordinate (C := C))

end ERealConvex

namespace SupportFunction

/-- The extended-real coordinate support function of a nonempty convex set is closed, proper,
convex, and positively homogeneous. -/
theorem coordinate_closedProperConvex_posHom {n : ℕ} (C : Set (Fin n → ℝ))
    (hCne : C.Nonempty) (hC : Convex ℝ C) :
    ERealFunction.ClosedConvexFunction (coordinate C) ∧
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (coordinate C) ∧
        PositivelyHomogeneous (coordinate C) :=
  (ERealConvex.exists_coordinate_support_iff (coordinate C)).mp ⟨C, hCne, hC, rfl⟩

/-- The extended-real coordinate support function of a nonempty convex set is subadditive. -/
theorem coordinate_subadditive {n : ℕ} (C : Set (Fin n → ℝ))
    (hCne : C.Nonempty) (hC : Convex ℝ C) :
    ∀ x y : Fin n → ℝ, coordinate C (x + y) ≤ coordinate C x + coordinate C y := by
  have h := coordinate_closedProperConvex_posHom C hCne hC
  exact subadditive_of_convex_posHom h.2.2 h.1.1 (coordinate_ne_bot_of_nonempty hCne)

/-- The extended-real coordinate support function of a nonempty convex set is lower
semicontinuous and subadditive in its direction. -/
theorem coordinate_lowerSemicontinuous_and_subadditive {n : ℕ} (C : Set (Fin n → ℝ))
    (hCne : C.Nonempty) (hC : Convex ℝ C) :
    LowerSemicontinuous (coordinate C) ∧
      ∀ x y : Fin n → ℝ, coordinate C (x + y) ≤ coordinate C x + coordinate C y :=
  ⟨(coordinate_closedProperConvex_posHom C hCne hC).1.2, coordinate_subadditive C hCne hC⟩

end SupportFunction

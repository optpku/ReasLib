/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yifan Bai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.HomogeneousHull
public import ReasLib.Analysis.Convex.ProperFunctionOn
import ReasLib.Analysis.Convex.FunctionOnOperations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The right-scalar perspective in real coordinates

The first coordinate of a lifted vector serves as the scale for the right
scalar multiple of `f` evaluated on the remaining coordinates. Negative
scales give `⊤`. For proper convex `f`, this perspective is proper convex
and positively homogeneous. It is the positively homogeneous convex hull
of the function supported on the scale-one slice with values given by `f`.
Fixing a point in the effective domain also gives a proper convex function
of the nonnegative scale.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 5.
-/

@[expose] public section

/-- The right-scalar perspective uses the first coordinate as the scale and the tail
as the point of evaluation. It is `⊤` at negative scales. -/
noncomputable def rightScalarPerspective {n : Nat} (f : (Fin n → ℝ) → EReal)
    (y : Fin (n + 1) → ℝ) : EReal :=
  if 0 ≤ y 0 then rightScalarMultiple f (y 0) (fun i => y i.succ) else ⊤

/-- The unit-slice kernel of `f` evaluates `f` on the tail of a vector when its
first coordinate is `1`, and is `⊤` off that slice. -/
noncomputable def rightScalarPerspectiveKernel {n : Nat} (f : (Fin n → ℝ) → EReal)
    (y : Fin (n + 1) → ℝ) : EReal :=
  if y 0 = 1 then f (fun i => y i.succ) else ⊤

/-- The perspective kernel is convex when `f` is convex. -/
private lemma convexFunctionOn_perspective_h {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f) :
    ConvexFunctionOn (S := (Set.univ : Set (Fin (n + 1) → Real)))
      (rightScalarPerspectiveKernel f) := by
  classical
  unfold ConvexFunctionOn
  intro p hp q hq a b ha hb hab
  have hp' :
      (if p.1 0 = (1 : Real) then f (fun i => p.1 i.succ) else (⊤ : EReal)) ≤
        (p.2 : EReal) :=
    (mem_epigraph_univ_iff
      (f := fun y => if y 0 = (1 : Real) then f (fun i => y i.succ) else (⊤ : EReal))).1 hp
  have hq' :
      (if q.1 0 = (1 : Real) then f (fun i => q.1 i.succ) else (⊤ : EReal)) ≤
        (q.2 : EReal) :=
    (mem_epigraph_univ_iff
      (f := fun y => if y 0 = (1 : Real) then f (fun i => y i.succ) else (⊤ : EReal))).1 hq
  have hp0 : p.1 0 = (1 : Real) := by
    by_contra hp0
    have htop : (⊤ : EReal) ≤ (p.2 : EReal) := by
      have hp'' := hp'
      rw [ite_eq_right hp0] at hp''
      exact hp''
    exact (not_top_le_coe p.2) htop
  have hq0 : q.1 0 = (1 : Real) := by
    by_contra hq0
    have htop : (⊤ : EReal) ≤ (q.2 : EReal) := by
      have hq'' := hq'
      rw [ite_eq_right hq0] at hq''
      exact hq''
    exact (not_top_le_coe q.2) htop
  have hp_f : f (fun i => p.1 i.succ) ≤ (p.2 : EReal) := by
    simpa [hp0] using hp'
  have hq_f : f (fun i => q.1 i.succ) ≤ (q.2 : EReal) := by
    simpa [hq0] using hq'
  have hconv_f :
      Convex ℝ (epigraph (Set.univ : Set (Fin n → Real)) f) := by
    simpa [ConvexFunctionOn] using hf
  have hp_epi :
      ((fun i => p.1 i.succ), p.2) ∈
        epigraph (Set.univ : Set (Fin n → Real)) f := by
    exact (mem_epigraph_univ_iff (f := f)).2 hp_f
  have hq_epi :
      ((fun i => q.1 i.succ), q.2) ∈
        epigraph (Set.univ : Set (Fin n → Real)) f := by
    exact (mem_epigraph_univ_iff (f := f)).2 hq_f
  have hcomb_epi :
      a • ((fun i => p.1 i.succ), p.2) + b • ((fun i => q.1 i.succ), q.2) ∈
        epigraph (Set.univ : Set (Fin n → Real)) f :=
    hconv_f hp_epi hq_epi ha hb hab
  have hcomb_le :
      f (a • (fun i => p.1 i.succ) + b • (fun i => q.1 i.succ)) ≤
        ((a * p.2 + b * q.2 : Real) : EReal) := by
    simpa [smul_eq_mul, mul_add, add_mul] using
      (mem_epigraph_univ_iff (f := f)).1 hcomb_epi
  have hy0 : (a • p + b • q).1 0 = (1 : Real) := by
    simp [hp0, hq0, hab, smul_eq_mul]
  have hy_succ :
      (fun i : Fin n => (a • p + b • q).1 i.succ) =
        a • (fun i : Fin n => p.1 i.succ) + b • (fun i : Fin n => q.1 i.succ) := by
    funext (i : Fin n)
    simp [Pi.smul_apply, smul_eq_mul]
  have hle :
      (if (a • p + b • q).1 0 = (1 : Real) then
          f (fun i => (a • p + b • q).1 i.succ)
        else
          (⊤ : EReal)) ≤ (a • p + b • q).2 := by
    simpa only [hy0, ite_true, hy_succ, Prod.snd_add, Prod.smul_snd, smul_eq_mul] using hcomb_le
  exact
    (mem_epigraph_univ_iff
      (f := fun y => if y 0 = (1 : Real) then f (fun i => y i.succ) else (⊤ : EReal))).2 hle

/-- At a positive scale `lam`, the right scalar multiple of the unit-slice kernel
equals `lam` times `f` of the inversely scaled tail on the slice `y 0 = lam`, and is
`⊤` elsewhere. -/
lemma rightScalarMultiple_perspectiveKernel_pos {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f)
    {lam : Real} (hlam : 0 < lam) (y : Fin (n + 1) → Real) :
    rightScalarMultiple (rightScalarPerspectiveKernel f) lam y =
      if y 0 = lam then (lam : EReal) * f (lam⁻¹ • fun i : Fin n => y i.succ) else ⊤ := by
  have hconv_h :
      ConvexFunctionOn (S := (Set.univ : Set (Fin (n + 1) → Real)))
        (fun y => if y 0 = (1 : Real) then f (fun i => y i.succ) else (⊤ : EReal)) :=
    convexFunctionOn_perspective_h (f := f) hf
  have hmul :=
    rightScalarMultiple_pos
      (f := fun y => if y 0 = (1 : Real) then f (fun i => y i.succ) else (⊤ : EReal))
      (lam := lam) hconv_h hlam y
  have hcond : (lam⁻¹ • y) 0 = (1 : Real) ↔ y 0 = lam :=
    by
      simpa only [Pi.smul_apply, smul_eq_mul] using
        (inv_mul_eq_one₀ (b := y 0) (ne_of_gt hlam)).trans eq_comm
  have hsmul :
      (fun i : Fin n => (lam⁻¹ • y) i.succ) = lam⁻¹ • (fun i : Fin n => y i.succ) := by
    funext i
    simp [Pi.smul_apply, smul_eq_mul]
  have hsmul' :
      lam⁻¹ • (fun i : Fin n => y i.succ) = (fun i : Fin n => lam⁻¹ * y i.succ) := by
    funext i
    simp [Pi.smul_apply, smul_eq_mul]
  by_cases hy : y 0 = lam
  · have hy' : lam⁻¹ * y 0 = (1 : Real) := by
      have hy'' : (lam⁻¹ • y) 0 = (1 : Real) := (hcond).2 hy
      simpa [Pi.smul_apply, smul_eq_mul] using hy''
    calc
      rightScalarMultiple
          (fun y => if y 0 = (1 : Real) then f (fun i => y i.succ) else (⊤ : EReal))
          lam y =
          ((lam : EReal) * f (fun i => lam⁻¹ * y i.succ)) := by
            simp [hmul, hy', Pi.smul_apply, smul_eq_mul]
      _ = ((lam : EReal) * f (lam⁻¹ • (fun i : Fin n => y i.succ))) := by
            simp [hsmul']
      _ =  if y 0 = lam then ((lam : EReal) *
        f (lam⁻¹ • (fun i : Fin n => y i.succ))) else (⊤ : EReal) := by
            simp [hy]
  · have hy' : lam⁻¹ * y 0 ≠ (1 : Real) := by
      intro h0
      apply hy
      apply (hcond).1
      simpa [Pi.smul_apply, smul_eq_mul] using h0
    calc
      rightScalarMultiple
          (fun y => if y 0 = (1 : Real) then f (fun i => y i.succ) else (⊤ : EReal))
          lam y = (⊤ : EReal) := by
            simp [hmul, hy', Pi.smul_apply, smul_eq_mul, EReal.coe_mul_top_of_pos hlam]
      _ = if y 0 = lam then
        ((lam : EReal) * f (lam⁻¹ • (fun i : Fin n => y i.succ))) else (⊤ : EReal) := by
            simp [hy]

/-- The perspective kernel has a nonempty epigraph when `f` is proper. -/
private lemma nonempty_epigraph_perspective_h {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f) :
    Set.Nonempty
      (epigraph (Set.univ : Set (Fin (n + 1) → Real))
        (rightScalarPerspectiveKernel f)) := by
  rcases hf.2.1 with ⟨⟨x0, μ⟩, hx0⟩
  have hx0' : f x0 ≤ (μ : EReal) := by
    exact (mem_epigraph_univ_iff (f := f)).1 hx0
  let y : Fin (n + 1) → Real := fun i => Fin.cases (1 : Real) x0 i
  have hy0 : y 0 = (1 : Real) := by
    simp [y]
  have hy_succ : (fun i : Fin n => y i.succ) = x0 := by
    funext i
    simp [y]
  have hy_le :
      (if y 0 = (1 : Real) then f (fun i => y i.succ) else (⊤ : EReal)) ≤
        (μ : EReal) := by
    simpa [hy0, hy_succ] using hx0'
  refine ⟨(y, μ), ?_⟩
  exact
    (mem_epigraph_univ_iff
      (f := fun y => if y 0 = (1 : Real) then f (fun i => y i.succ) else (⊤ : EReal))).2 hy_le

/-- For proper convex `f`, its right-scalar perspective is proper convex and
positively homogeneous on the whole coordinate space. It equals the positively homogeneous
convex hull of the unit-slice kernel. -/
theorem perspective_posHomogeneous_convex {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f) :
    let g : (Fin (n + 1) → Real) → EReal :=
      rightScalarPerspective f
    let h : (Fin (n + 1) → Real) → EReal :=
      rightScalarPerspectiveKernel f
    ProperConvexFunctionOn (S := (Set.univ : Set (Fin (n + 1) → Real))) g ∧
      PositivelyHomogeneous g ∧
      g = positivelyHomogeneousConvexFunctionGenerated (n := n + 1) h := by
  classical
  let g : (Fin (n + 1) → Real) → EReal :=
    fun y =>
      if 0 ≤ y 0 then
        rightScalarMultiple f (y 0) (fun i => y i.succ)
      else
        (⊤ : EReal)
  let h : (Fin (n + 1) → Real) → EReal := rightScalarPerspectiveKernel f
  have hconv_h :
      ConvexFunctionOn (S := (Set.univ : Set (Fin (n + 1) → Real))) h :=
    convexFunctionOn_perspective_h (f := f) hf.1
  have hne_epi_h :
      Set.Nonempty (epigraph (Set.univ : Set (Fin (n + 1) → Real)) h) :=
    nonempty_epigraph_perspective_h (f := f) hf
  have hfinite : ∃ y, h y ≠ (⊤ : EReal) := by
    rcases hne_epi_h with ⟨p, hp⟩
    refine ⟨p.1, ?_⟩
    have hp' : h p.1 ≤ (p.2 : EReal) := by
      exact (mem_epigraph_univ_iff (f := h)).1 hp
    intro htop
    have hp'' := hp'
    rw [htop] at hp''
    exact (not_top_le_coe p.2) hp''
  have hrep :=
    infimumRepresentation_posHomogeneousHull (n := n + 1) (h := h) hconv_h hfinite
  let ph := positivelyHomogeneousConvexFunctionGenerated (n := n + 1) h
  have hrep0 :
      ∀ y : Fin (n + 1) → Real,
        ph y =
          sInf { z : EReal | ∃ lam : Real, 0 ≤ lam ∧ z = rightScalarMultiple h lam y } := by
    simpa [ph] using hrep.1
  have hrep_pos :
      ∀ y : Fin (n + 1) → Real, y ≠ 0 →
        ph y =
          sInf { z : EReal | ∃ lam : Real, 0 < lam ∧ z = rightScalarMultiple h lam y } := by
    intro y hy
    have h' := hrep.2 y (Or.inl hy)
    simpa [ph] using h'
  have hgh : g = ph := by
    funext y
    by_cases hy : y = 0
    · subst hy
      have hne_epi_f :
          Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) f) := hf.2.1
      have hval_f0 := rightScalarMultiple_zero_eval (f := f) hne_epi_f (0)
      have hg0 : g 0 = (0 : EReal) := by
        calc
          g 0 = rightScalarMultiple f 0 (fun i : Fin n => 0) := by
                simp [g]
          _ = rightScalarMultiple f 0 (0 : Fin n → Real) := by
                rfl
          _ = (0 : EReal) := by
                simpa using hval_f0
      have hval_h0 := rightScalarMultiple_zero_eval (f := h) hne_epi_h (0)
      set S0 : Set EReal :=
        { z : EReal | ∃ lam : Real, 0 ≤ lam ∧ z = rightScalarMultiple h lam (0) }
      have hmem0 : (0 : EReal) ∈ S0 := by
        refine ⟨0, le_rfl, ?_⟩
        simp [hval_h0]
      have hle : sInf S0 ≤ (0 : EReal) := sInf_le hmem0
      have hge : (0 : EReal) ≤ sInf S0 := by
        refine le_sInf ?_
        intro z hz
        rcases hz with ⟨lam, hlam, rfl⟩
        by_cases h0 : lam = 0
        · subst h0
          simp [hval_h0]
        · have hlam' : 0 < lam := lt_of_le_of_ne hlam (Ne.symm h0)
          have hform :=
            rightScalarMultiple_perspectiveKernel_pos (f := f) hf.1 hlam' (0)
          have hne : (0 : Real) ≠ lam := by linarith
          have htop' : rightScalarMultiple h lam 0 = (⊤ : EReal) := by
            simpa [hne] using hform
          simp [htop']
      have hSinf : sInf S0 = (0 : EReal) := le_antisymm hle hge
      have hph0 : ph 0 = (0 : EReal) := by
        have hrep0' := hrep0 (0)
        simp [S0, hSinf] at hrep0'
        exact hrep0'
      simp [hg0, hph0]
    · have hph := hrep_pos y hy
      set Spos : Set EReal :=
        { z : EReal | ∃ lam : Real, 0 < lam ∧ z = rightScalarMultiple h lam y }
      have hph' : ph y = sInf Spos := by
        simpa [Spos] using hph
      have hy0 := lt_trichotomy (y 0) 0
      rcases hy0 with hyneg | hyzero | hypos
      · have htop : sInf Spos = (⊤ : EReal) := by
          refine le_antisymm le_top ?_
          refine le_sInf ?_
          intro z hz
          rcases hz with ⟨lam, hlam, rfl⟩
          have hform :=
            rightScalarMultiple_perspectiveKernel_pos (f := f) hf.1 hlam y
          have hne : y 0 ≠ lam := by linarith
          have htop' : rightScalarMultiple h lam y = (⊤ : EReal) := by
            simpa [hne] using hform
          simp [htop']
        have hg : g y = (⊤ : EReal) := by
          have : ¬ 0 ≤ y 0 := by exact not_le.mpr hyneg
          simp [g, this]
        simp [hph', Spos, htop, hg]
      · have htop : sInf Spos = (⊤ : EReal) := by
          refine le_antisymm le_top ?_
          refine le_sInf ?_
          intro z hz
          rcases hz with ⟨lam, hlam, rfl⟩
          have hform :=
            rightScalarMultiple_perspectiveKernel_pos (f := f) hf.1 hlam y
          have hne : y 0 ≠ lam := by linarith
          have htop' : rightScalarMultiple h lam y = (⊤ : EReal) := by
            simpa [hne] using hform
          simp [htop']
        have hne_epi_f :
            Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) f) := hf.2.1
        have hval_f0 :=
          rightScalarMultiple_zero_eval (f := f) hne_epi_f (fun i : Fin n => y i.succ)
        have hg : g y = (⊤ : EReal) := by
          have : (fun i : Fin n => y i.succ) ≠ 0 := by
            intro hzero
            apply hy
            funext i
            cases i using Fin.cases with
            | zero =>
                simp [hyzero]
            | succ j =>
                have hj := congrArg (fun f => f j) hzero
                simp at hj
                exact hj
          simp [g, hyzero, hval_f0, this]
        simp [hph', Spos, htop, hg]
      · have hle : sInf Spos ≤ rightScalarMultiple h (y 0) y := by
          exact sInf_le ⟨y 0, hypos, rfl⟩
        have hge : rightScalarMultiple h (y 0) y ≤ sInf Spos := by
          refine le_sInf ?_
          intro z hz
          rcases hz with ⟨lam, hlam, rfl⟩
          by_cases hylam : y 0 = lam
          · subst hylam
            exact le_rfl
          · have hform :=
              rightScalarMultiple_perspectiveKernel_pos (f := f) hf.1 hlam y
            have htop' : rightScalarMultiple h lam y = (⊤ : EReal) := by
              simpa [hylam] using hform
            simp [htop']
        have hSinf : sInf Spos = rightScalarMultiple h (y 0) y := by
          exact le_antisymm hle hge
        have hform1 :
            rightScalarMultiple h (y 0) y =
              ((y 0 : Real) : EReal) * f ((y 0)⁻¹ • fun i => y i.succ) := by
          have hform1' := rightScalarMultiple_perspectiveKernel_pos (f := f) hf.1 hypos y
          simp at hform1'
          exact hform1'
        have hright :
            rightScalarMultiple f (y 0) (fun i => y i.succ) =
              ((y 0 : Real) : EReal) * f ((y 0)⁻¹ • fun i => y i.succ) :=
          rightScalarMultiple_pos (f := f) (lam := y 0) hf.1 hypos (fun i => y i.succ)
        have hg : g y = rightScalarMultiple h (y 0) y := by
          have : 0 ≤ y 0 := le_of_lt hypos
          calc
            g y = rightScalarMultiple f (y 0) (fun i => y i.succ) := by
              simp [g, this]
            _ = ((y 0 : Real) : EReal) * f ((y 0)⁻¹ • fun i => y i.succ) := hright
            _ = rightScalarMultiple h (y 0) y := by
              simp [hform1]
        calc
          g y = rightScalarMultiple h (y 0) y := hg
          _ = sInf Spos := by simp [hSinf]
          _ = ph y := by simp [hph']
  have hmax := maximality_posHomogeneousHull (n := n + 1) (h := h) hconv_h
  have hconv_ph :
      ConvexFunctionOn (S := (Set.univ : Set (Fin (n + 1) → Real))) ph :=
    (hmax.2.1).1
  have hpos_ph : PositivelyHomogeneous ph := (hmax.2.1).2.1
  have hconv_g :
      ConvexFunctionOn (S := (Set.univ : Set (Fin (n + 1) → Real))) g := by
    simpa [hgh] using hconv_ph
  have hpos_g : PositivelyHomogeneous g := by
    simpa [hgh] using hpos_ph
  have hne_epi_f :
      Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) f) := hf.2.1
  have hval_f0 := rightScalarMultiple_zero_eval (f := f) hne_epi_f (0)
  have hg0 : g 0 = (0 : EReal) := by
    calc
      g 0 = rightScalarMultiple f 0 (fun i : Fin n => 0) := by
            simp [g]
      _ = rightScalarMultiple f 0 (0 : Fin n → Real) := by
            rfl
      _ = (0 : EReal) := by
            simpa using hval_f0
  have hne_epi_g :
      Set.Nonempty (epigraph (Set.univ : Set (Fin (n + 1) → Real)) g) := by
    refine ⟨(0, 0), ?_⟩
    exact (mem_epigraph_univ_iff (f := g)).2 (by simp [hg0])
  have hnotbot :
      ∀ y ∈ (Set.univ : Set (Fin (n + 1) → Real)), g y ≠ (⊥ : EReal) := by
    intro y hyS
    by_cases hy0 : 0 ≤ y 0
    · have hg : g y = rightScalarMultiple f (y 0) (fun i => y i.succ) := by
        simp [g, hy0]
      by_cases hpos : 0 < y 0
      · have hright :=
          rightScalarMultiple_pos (f := f) (lam := y 0) hf.1 hpos (fun i => y i.succ)
        have hne :
            f ((y 0)⁻¹ • fun i => y i.succ) ≠ (⊥ : EReal) := by
          exact hf.2.2 _ (by simp)
        have hmul_ne :
            ((y 0 : Real) : EReal) *
              f ((y 0)⁻¹ • fun i => y i.succ) ≠ (⊥ : EReal) :=
          ereal_mul_ne_bot_of_pos (r := y 0) hpos hne
        have hgy :
            g y =
              ((y 0 : Real) : EReal) * f ((y 0)⁻¹ • fun i => y i.succ) := by
          simpa [hg] using hright
        simpa [hgy] using hmul_ne
      · have hy0' : y 0 = 0 := by linarith
        have hval :=
          rightScalarMultiple_zero_eval (f := f) hne_epi_f (fun i : Fin n => y i.succ)
        have hgy :
            g y = if (fun i : Fin n => y i.succ) = 0 then (0 : EReal) else (⊤ : EReal) := by
          simp [g, hy0', hval]
        by_cases hsucc : (fun i : Fin n => y i.succ) = 0
        · simp [hgy, hsucc]
        · simp [hgy, hsucc]
    · have hgy : g y = (⊤ : EReal) := by
        simp [g, hy0]
      simp [hgy]
  have hproper_g :
      ProperConvexFunctionOn (S := (Set.univ : Set (Fin (n + 1) → Real))) g :=
    ⟨hconv_g, hne_epi_g, hnotbot⟩
  exact ⟨hproper_g, hpos_g, hgh⟩

/-- For a proper convex `f` and a point `x` in its effective domain, the
right scalar multiple evaluated at `x` is proper convex as a function of the nonnegative
scale. -/
theorem properConvexFunctionOn_perspective_param {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f) :
    ∀ x : Fin n → Real, x ∈ effectiveDomain Set.univ f →
      ProperConvexFunctionOn (S := {t : Fin 1 → Real | 0 ≤ t 0})
        (fun t => rightScalarMultiple f (t 0) x) := by
  classical
  intro x hx
  let g : (Fin (n + 1) → Real) → EReal :=
    fun y =>
      if 0 ≤ y 0 then
        rightScalarMultiple f (y 0) (fun i => y i.succ)
      else
        (⊤ : EReal)
  let lift : (Fin 1 → Real) → (Fin (n + 1) → Real) :=
    fun t => Fin.cases (t 0) x
  have hpers := perspective_posHomogeneous_convex (n := n) (f := f) hf
  have hpers' :
      ProperConvexFunctionOn (S := (Set.univ : Set (Fin (n + 1) → Real))) g ∧
        PositivelyHomogeneous g ∧
        g =
          positivelyHomogeneousConvexFunctionGenerated (n := n + 1)
            (fun y =>
              if y 0 = (1 : Real) then f (fun i => y i.succ) else (⊤ : EReal)) := by
    exact hpers
  have hproper_g :
      ProperConvexFunctionOn (S := (Set.univ : Set (Fin (n + 1) → Real))) g :=
    hpers'.1
  have hconv_g :
      ConvexFunctionOn (S := (Set.univ : Set (Fin (n + 1) → Real))) g :=
    hproper_g.1
  have hnotbot_g :
      ∀ y ∈ (Set.univ : Set (Fin (n + 1) → Real)), g y ≠ (⊥ : EReal) :=
    hproper_g.2.2
  have hseg_g :=
    (convexFunctionOn_iff_segment_inequality (C := (Set.univ : Set (Fin (n + 1) → Real)))
        (f := g) (hC := convex_univ) (hnotbot := hnotbot_g)).1 hconv_g
  have hC :
      Convex ℝ ({t : Fin 1 → Real | 0 ≤ t 0} : Set (Fin 1 → Real)) := by
    intro t1 ht1 t2 ht2 a b ha hb hab
    have ha' : 0 ≤ a := ha
    have hb' : 0 ≤ b := hb
    have ht1' : 0 ≤ t1 0 := by
      simpa using ht1
    have ht2' : 0 ≤ t2 0 := by
      simpa using ht2
    have hcomb0 :
        0 ≤ ((a • t1 + b • t2) 0) := by
      have hcomb0' : 0 ≤ a * t1 0 + b * t2 0 := by
        nlinarith [ht1', ht2', ha', hb']
      simpa [Pi.smul_apply, smul_eq_mul] using hcomb0'
    simpa using hcomb0
  have hnotbot_phi :
      ∀ t ∈ ({t : Fin 1 → Real | 0 ≤ t 0} : Set (Fin 1 → Real)),
        rightScalarMultiple f (t 0) x ≠ (⊥ : EReal) := by
    intro t ht
    by_cases hpos : 0 < t 0
    · have hright :=
        rightScalarMultiple_pos (f := f) (lam := t 0) hf.1 hpos x
      have hne : f ((t 0)⁻¹ • x) ≠ (⊥ : EReal) := by
        exact hf.2.2 _ (by simp)
      have hmul_ne :
          ((t 0 : Real) : EReal) * f ((t 0)⁻¹ • x) ≠ (⊥ : EReal) :=
        ereal_mul_ne_bot_of_pos (r := t 0) hpos hne
      have hgy : rightScalarMultiple f (t 0) x =
          ((t 0 : Real) : EReal) * f ((t 0)⁻¹ • x) := by
        simpa using hright
      simpa [hgy] using hmul_ne
    · have ht0' : 0 ≤ t 0 := by
        simpa using ht
      have ht0 : t 0 = 0 := by linarith
      have hne_epi_f :
          Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) f) := hf.2.1
      have hval := rightScalarMultiple_zero_eval (f := f) hne_epi_f x
      have hgy :
          rightScalarMultiple f (t 0) x =
            if x = 0 then (0 : EReal) else (⊤ : EReal) := by
          simp [ht0, hval]
      by_cases hx0 : x = 0
      · subst hx0
        have hgy0 := hgy
        simp at hgy0
        simp [hgy0]
      · have hgy0 := hgy
        simp [hx0] at hgy0
        simp [hgy0]
  have hphi_conv :
      ConvexFunctionOn (S := {t : Fin 1 → Real | 0 ≤ t 0})
        (fun t => rightScalarMultiple f (t 0) x) := by
    refine
      (convexFunctionOn_iff_segment_inequality (C := {t : Fin 1 → Real | 0 ≤ t 0})
          (f := fun t => rightScalarMultiple f (t 0) x)
          (hC := hC) (hnotbot := hnotbot_phi)).2 ?_
    intro t1 ht1 t2 ht2 θ hθ0 hθ1
    have ht1' : 0 ≤ t1 0 := by
      simpa using ht1
    have ht2' : 0 ≤ t2 0 := by
      simpa using ht2
    have hcomb0' : 0 ≤ ((1 - θ) • t1 + θ • t2) 0 := by
      have hθ0' : 0 ≤ θ := le_of_lt hθ0
      have hθ1' : 0 ≤ 1 - θ := by linarith
      have hcomb0'' : 0 ≤ (1 - θ) * t1 0 + θ * t2 0 := by
        nlinarith [ht1', ht2', hθ0', hθ1']
      simpa [Pi.smul_apply, smul_eq_mul] using hcomb0''
    have hlift :
        (1 - θ) • lift t1 + θ • lift t2 =
          lift ((1 - θ) • t1 + θ • t2) := by
      funext i
      cases i using Fin.cases with
      | zero =>
          simp [lift, Pi.smul_apply, smul_eq_mul]
      | succ j =>
          simp [lift, Pi.smul_apply, smul_eq_mul]
          ring
    have hg1 : g (lift t1) = rightScalarMultiple f (t1 0) x := by
      simp [g, lift, ht1']
    have hg2 : g (lift t2) = rightScalarMultiple f (t2 0) x := by
      simp [g, lift, ht2']
    have hg3 :
        g (lift ((1 - θ) • t1 + θ • t2)) =
          rightScalarMultiple f (((1 - θ) • t1 + θ • t2) 0) x := by
      have hcomb0'' : 0 ≤ (1 - θ) * t1 0 + θ * t2 0 := by
        simpa [Pi.smul_apply, smul_eq_mul] using hcomb0'
      simp [g, lift, hcomb0'', Pi.smul_apply, smul_eq_mul]
    have hineq :=
      hseg_g (lift t1) (by simp) (lift t2) (by simp) θ hθ0 hθ1
    have hineq' :
        g (lift ((1 - θ) • t1 + θ • t2)) ≤
          ((1 - θ : Real) : EReal) * g (lift t1) +
            ((θ : Real) : EReal) * g (lift t2) := by
      simpa [hlift] using hineq
    simpa [hg1, hg2, hg3] using hineq'
  have hne_epi :
      Set.Nonempty (epigraph (S := {t : Fin 1 → Real | 0 ≤ t 0})
        (fun t => rightScalarMultiple f (t 0) x)) := by
    rcases hx with ⟨μ, hμ⟩
    have hμ' : f x ≤ (μ : EReal) := by
      exact (mem_epigraph_univ_iff (f := f)).1 hμ
    have hpos : 0 < (1 : Real) := by norm_num
    have hright :=
      rightScalarMultiple_pos (f := f) (lam := 1) hf.1 hpos x
    have hval : rightScalarMultiple f 1 x = f x := by
      simpa using hright
    refine ⟨(fun _ => (1 : Real), μ), ?_⟩
    have : rightScalarMultiple f (1 : Real) x ≤ (μ : EReal) := by
      simpa [hval] using hμ'
    have hmem : (fun _ => (1 : Real)) ∈ ({t : Fin 1 → Real | 0 ≤ t 0} : Set (Fin 1 → Real)) := by
      simp
    have hpair :
        (fun _ => (1 : Real)) ∈ ({t : Fin 1 → Real | 0 ≤ t 0} : Set (Fin 1 → Real)) ∧
          rightScalarMultiple f (1 : Real) x ≤ (μ : EReal) := by
      exact ⟨hmem, this⟩
    exact hpair
  have hnotbot :
      ∀ t ∈ ({t : Fin 1 → Real | 0 ≤ t 0} : Set (Fin 1 → Real)),
        rightScalarMultiple f (t 0) x ≠ (⊥ : EReal) :=
    hnotbot_phi
  exact ⟨hphi_conv, hne_epi, hnotbot⟩

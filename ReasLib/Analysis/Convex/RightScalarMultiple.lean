/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yifan Bai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionOn
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.ProperFunctionOn
public import ReasLib.Analysis.Convex.PositiveHomogeneous
public import ReasLib.Data.EReal.SMul
import ReasLib.Data.EReal.RealBounds
import ReasLib.Data.EReal.PositiveScaling
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set

/-!
# Right scalar multiplication of convex functions

The right scalar multiple of an extended-real function is obtained by
dilating its epigraph and taking the infimum of the real heights at each
point. At a positive scale `λ` the value is `λ f (x / λ)`. At scale zero,
a nonempty epigraph yields the indicator of the origin. Invariance under all
positive scales characterizes positive homogeneity.

The module also computes the scales of shifted indicators and gives
formulas for sums and maxima from unit-scale epigraphs using Minkowski sums
and intersections.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 5 and 9.
-/

@[expose] public section

open scoped Pointwise

/-- The right scalar multiple of an extended-real function is the infimum of the real heights
in each vertical fiber of its epigraph dilated by `lam`. An empty fiber gives `⊤`. -/
noncomputable def rightScalarMultiple {n : Nat} (f : (Fin n → Real) → EReal) (lam : Real) :
    (Fin n → Real) → EReal :=
  fun x =>
    sInf ((fun μ : ℝ => (μ : EReal)) '' { μ : ℝ |
      (x, μ) ∈
        Set.image (fun p : (Fin n → Real) × Real => lam • p)
          (epigraph (Set.univ : Set (Fin n → Real)) f) })

/-- For positive `lam`, membership in the epigraph dilated by `lam` is equivalent to
the original epigraph inequality at the point and height divided by `lam`. -/
lemma mem_image_smul_epigraph_iff {n : Nat} {f : (Fin n → Real) → EReal} {lam : Real}
    (hlam : 0 < lam) {x : Fin n → Real} {μ : Real} :
    (x, μ) ∈
        Set.image (fun p : (Fin n → Real) × Real => lam • p)
          (epigraph (Set.univ : Set (Fin n → Real)) f) ↔
      f (lam⁻¹ • x) ≤ ((μ / lam : Real) : EReal) := by
  constructor
  · rintro ⟨⟨y, ν⟩, hp, heq⟩
    have hx : lam • y = x := congrArg Prod.fst heq
    have hμ : lam * ν = μ := congrArg Prod.snd heq
    rw [← hx, ← hμ, inv_smul_smul₀ hlam.ne', mul_comm lam ν,
      mul_div_cancel_right₀ ν hlam.ne']
    exact (mem_epigraph_univ_iff).mp hp
  · intro h
    refine ⟨(lam⁻¹ • x, μ / lam), (mem_epigraph_univ_iff).mpr h, Prod.ext ?_ ?_⟩
    · exact smul_inv_smul₀ hlam.ne' x
    · change lam * (μ / lam) = μ
      rw [mul_comm, div_mul_cancel₀ _ hlam.ne']

/-- The infimum over a scaled epigraph fiber equals the scaled value of `f`. -/
private lemma sInf_fiber_smul_eq {n : Nat} {f : (Fin n → Real) → EReal} {lam : Real}
    (hlam : 0 < lam) (x : Fin n → Real) :
    sInf ((fun μ : ℝ => (μ : EReal)) '' { μ : ℝ |
      (x, μ) ∈
        Set.image (fun p : (Fin n → Real) × Real => lam • p)
          (epigraph (Set.univ : Set (Fin n → Real)) f) }) =
      (lam : EReal) * f (lam⁻¹ • x) := by
  have hset :
      { μ : ℝ | (x, μ) ∈
        Set.image (fun p : (Fin n → Real) × Real => lam • p)
          (epigraph (Set.univ : Set (Fin n → Real)) f) } =
        { μ : ℝ | f (lam⁻¹ • x) ≤ ((μ / lam : ℝ) : EReal) } := by
    ext μ
    exact mem_image_smul_epigraph_iff hlam
  rw [hset]
  cases f (lam⁻¹ • x) using EReal.rec with
  | bot =>
      have hfiber : {μ : ℝ | (⊥ : EReal) ≤ ((μ / lam : ℝ) : EReal)} = Set.univ := by
        apply Set.eq_univ_of_forall
        intro μ
        change (⊥ : EReal) ≤ ((μ / lam : ℝ) : EReal)
        exact bot_le
      rw [hfiber, EReal.sInf_image_real_univ, EReal.coe_mul_bot_of_pos hlam]
  | top => simp [EReal.coe_mul_top_of_pos hlam]
  | coe r =>
      have hfiber : {μ : ℝ | (r : EReal) ≤ ((μ / lam : ℝ) : EReal)} =
          {μ : ℝ | lam * r ≤ μ} := by
        ext μ
        change ((r : EReal) ≤ ((μ / lam : ℝ) : EReal)) ↔ lam * r ≤ μ
        rw [EReal.coe_le_coe_iff, le_div_iff₀ hlam, mul_comm r lam]
      rw [hfiber, ← EReal.coe_mul]
      apply le_antisymm
      · refine sInf_le ⟨lam * r, ?_, rfl⟩
        change lam * r ≤ lam * r
        exact le_rfl
      · apply le_sInf
        rintro _ ⟨μ, hμ, rfl⟩
        exact EReal.coe_le_coe_iff.mpr hμ

/-- When the epigraph is nonempty, its zero right scalar multiple is zero at the origin
and `⊤` elsewhere. -/
lemma rightScalarMultiple_zero_eval {n : Nat} {f : (Fin n → Real) → EReal}
    (hne : Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) f)) :
    ∀ x : Fin n → Real,
      rightScalarMultiple f 0 x = (if x = 0 then (0 : EReal) else ⊤) := by
  classical
  intro x
  have himage :
      Set.image (fun p : (Fin n → Real) × Real => (0 : Real) • p)
          (epigraph (Set.univ : Set (Fin n → Real)) f) =
        {(0 : (Fin n → Real) × Real)} :=
    Set.zero_smul_set hne
  by_cases hx : x = 0
  · subst hx
    have hset :
        { μ : ℝ | ((0 : Fin n → Real), μ) ∈ ({(0 : (Fin n → Real) × Real)} : Set _) } =
          ({0} : Set ℝ) := by
      ext μ; simp
    rw [rightScalarMultiple, himage, hset]
    simp
  · have hset :
        { μ : ℝ | (x, μ) ∈ ({(0 : (Fin n → Real) × Real)} : Set _) } = (∅ : Set ℝ) := by
        ext μ; simp [hx]
    rw [rightScalarMultiple, himage, hset]
    simp [hx]

/-- For a convex function and `lam > 0`, the right scalar multiple at `x` is
`lam` times the original value at `lam⁻¹ • x`. -/
theorem rightScalarMultiple_pos {n : Nat} {f : (Fin n → Real) → EReal} {lam : Real}
    (_hf : ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f) (hlam : 0 < lam) :
    ∀ x : Fin n → Real,
      rightScalarMultiple f lam x = ((lam : Real) : EReal) * f (lam⁻¹ • x) := by
  intro x
  exact sInf_fiber_smul_eq hlam x

/-- A convex function with a value below `⊤` has zero right scalar multiple equal to the
extended-real indicator of the origin. -/
theorem rightScalarMultiple_zero_eq_extendedIndicator {n : Nat}
    {f : (Fin n → ℝ) → EReal} (_hf : ConvexFunctionOn Set.univ f)
    (hfinite : ∃ x, f x ≠ ⊤) :
    rightScalarMultiple f 0 = extendedIndicator ({0} : Set (Fin n → ℝ)) := by
  classical
  obtain ⟨x, hx⟩ := hfinite
  obtain ⟨r, hr, _⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr hx)
  have hne : (epigraph Set.univ f).Nonempty :=
    ⟨(x, r), mem_epigraph_univ_iff.mpr hr.le⟩
  funext y
  rw [rightScalarMultiple_zero_eval hne y]
  by_cases hy : y = 0
  · rw [ite_eq_left hy, extendedIndicator_of_mem (Set.mem_singleton_iff.mpr hy)]
  · rw [ite_eq_right hy, extendedIndicator_of_not_mem (fun h => hy (Set.mem_singleton_iff.mp h))]

/-- If `f` is positively homogeneous, all positive right scalar multiples equal `f`. -/
private lemma rightScalarMultiple_eq_self_of_posHom {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f)
    (hpos : PositivelyHomogeneous f) :
    ∀ lam : Real, 0 < lam → rightScalarMultiple f lam = f := by
  intro lam hlam
  funext x
  rw [rightScalarMultiple_pos hf hlam]
  simpa only [smul_inv_smul₀ hlam.ne', EReal.real_smul_def] using
    (hpos.map_smul_of_pos hlam (lam⁻¹ • x)).symm

/-- If every positive right scalar multiple equals `f`, then `f` is positively homogeneous. -/
private lemma posHom_of_rightScalarMultiple_eq_self {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f)
    (hscale : ∀ lam : Real, 0 < lam → rightScalarMultiple f lam = f) :
    PositivelyHomogeneous f := by
  intro x lam hlam
  have h := rightScalarMultiple_pos hf hlam (lam • x)
  rw [hscale lam hlam, inv_smul_smul₀ hlam.ne'] at h
  simpa only [EReal.real_smul_def] using h

/-- A convex function is positively homogeneous if and only if every strictly positive
right scalar multiple equals the function itself. -/
theorem positivelyHomogeneous_iff_rightScalarMultiple_eq {n : Nat}
    {f : (Fin n → Real) → EReal}
    (hf : ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f) :
    PositivelyHomogeneous f ↔
      ∀ lam : Real, 0 < lam → rightScalarMultiple f lam = f := by
  constructor
  · intro hpos
    exact rightScalarMultiple_eq_self_of_posHom (hf := hf) hpos
  · intro hscale
    exact posHom_of_rightScalarMultiple_eq_self (hf := hf) hscale

/-- The `λ ≥ 0` right-scalar-multiple values are obtained by inserting the `λ = 0` value. -/
lemma rightScalarMultiple_set_eq_insert {n : Nat} {h : (Fin n → Real) → EReal}
    (x : Fin n → Real) :
    { z : EReal | ∃ lam : Real, 0 ≤ lam ∧ z = rightScalarMultiple h lam x } =
      Set.insert (rightScalarMultiple h 0 x)
        { z : EReal | ∃ lam : Real, 0 < lam ∧ z = rightScalarMultiple h lam x } := by
  ext z
  constructor
  · intro hz
    rcases hz with ⟨lam, hlam, rfl⟩
    by_cases h0 : lam = 0
    · subst h0
      exact (Set.mem_insert_iff).2 (Or.inl rfl)
    · have hlam' : 0 < lam := lt_of_le_of_ne hlam (Ne.symm h0)
      exact (Set.mem_insert_iff).2 (Or.inr ⟨lam, hlam', rfl⟩)
  · intro hz
    rcases (Set.mem_insert_iff).1 hz with hz | hz
    · refine ⟨0, le_rfl, ?_⟩
      simp [hz]
    · rcases hz with ⟨lam, hlam, rfl⟩
      exact ⟨lam, le_of_lt hlam, rfl⟩

/-- If `h 0 < ⊤`, then the infimum of positive right scalar multiples at `0` is `≤ 0`. -/
lemma sInf_rightScalarMultiple_pos_le_zero {n : Nat} {h : (Fin n → Real) → EReal}
    (hh : ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) h)
    (h0 : h 0 < (⊤ : EReal)) :
    sInf { z : EReal | ∃ lam : Real, 0 < lam ∧ z = rightScalarMultiple h lam 0 } ≤ (0 : EReal) := by
  classical
  set S : Set EReal := { z : EReal | ∃ lam : Real, 0 < lam ∧ z = rightScalarMultiple h lam 0 }
  cases hval : h 0 using EReal.rec with
  | bot =>
      have hmem : (⊥ : EReal) ∈ S := by
        refine ⟨1, by norm_num, ?_⟩
        have hpos : 0 < (1 : Real) := by norm_num
        have hmul := rightScalarMultiple_pos (f := h) (lam := 1) hh hpos (0)
        simpa [hval] using hmul.symm
      have hle : sInf S ≤ (⊥ : EReal) := sInf_le hmem
      exact le_trans hle bot_le
  | top =>
      simp [hval] at h0
  | coe r =>
      by_cases hr : r ≤ 0
      · have hmem : ((r : Real) : EReal) ∈ S := by
          refine ⟨1, by norm_num, ?_⟩
          have hpos : 0 < (1 : Real) := by norm_num
          have hmul := rightScalarMultiple_pos (f := h) (lam := 1) hh hpos (0)
          simpa [hval] using hmul.symm
        have hle : sInf S ≤ ((r : Real) : EReal) := sInf_le hmem
        have hle' : ((r : Real) : EReal) ≤ (0 : EReal) :=
          (EReal.coe_le_coe_iff).2 hr
        exact le_trans hle hle'
      · have hrpos : 0 < r := lt_of_not_ge hr
        refine (sInf_le_iff).2 ?_
        intro b hb
        have hb' : ∀ z ∈ S, b ≤ z := by
          simpa [lowerBounds] using hb
        cases hbval : b using EReal.rec with
        | bot =>
            simp
        | top =>
            have hmem : ((r : Real) : EReal) ∈ S := by
              refine ⟨1, by norm_num, ?_⟩
              have hpos : 0 < (1 : Real) := by norm_num
              have hmul := rightScalarMultiple_pos (f := h) (lam := 1) hh hpos (0)
              simpa [hval] using hmul.symm
            have hle : (⊤ : EReal) ≤ ((r : Real) : EReal) := by
              simpa [hbval] using hb' _ hmem
            have htop : ((r : Real) : EReal) = (⊤ : EReal) := (top_le_iff).1 hle
            simp at htop
        | coe s =>
            by_cases hs : s ≤ 0
            · exact (EReal.coe_le_coe_iff).2 hs
            · have hspos : 0 < s := lt_of_not_ge hs
              set lam : Real := s / (2 * r)
              have hlam : 0 < lam := by
                have hden : 0 < (2 * r) := by nlinarith [hrpos]
                exact div_pos hspos hden
              have hmul : rightScalarMultiple h lam 0 = ((lam * r : Real) : EReal) := by
                have hmul' := rightScalarMultiple_pos (f := h) (lam := lam) hh hlam (0)
                simpa [hval, EReal.coe_mul, mul_comm, mul_left_comm, mul_assoc] using hmul'
              have hmem : ((lam * r : Real) : EReal) ∈ S := by
                refine ⟨lam, hlam, ?_⟩
                simp [hmul]
              have hle : b ≤ ((lam * r : Real) : EReal) := hb' _ hmem
              have hle' : (s : Real) ≤ lam * r := by
                have hle'' : (s : EReal) ≤ ((lam * r : Real) : EReal) := by
                  simpa [hbval] using hle
                exact (EReal.coe_le_coe_iff).1 hle''
              have hrne : r ≠ 0 := ne_of_gt hrpos
              have hcalc : lam * r = s / 2 := by
                dsimp [lam]
                field_simp [hrne, mul_comm, mul_left_comm, mul_assoc]
              have : s ≤ s / 2 := by simpa [hcalc] using hle'
              have : False := by nlinarith [hspos, this]
              exact this.elim

/-- For positive `lam`, the right scalar multiple of `extendedIndicator C + 1` is explicit. -/
lemma rightScalarMultiple_extendedIndicator_add_one_pos {n : Nat} {C : Set (Fin n → Real)}
    (hCne : C.Nonempty) (hCconv : Convex ℝ C) {lam : Real} (hlam : 0 < lam)
    (x : Fin n → Real) :
    rightScalarMultiple (fun y => extendedIndicator C y + (1 : EReal)) lam x =
      extendedIndicator ((fun y => lam • y) '' C) x + ((lam : Real) : EReal) := by
  classical
  have hconv :
      ConvexFunctionOn (Set.univ : Set (Fin n → Real))
        (fun y => extendedIndicator C y + (1 : EReal)) :=
    convexFunctionOn_extendedIndicator_add_const (C := C) hCne hCconv 1
  have hmul :=
    rightScalarMultiple_pos (f := fun y => extendedIndicator C y + (1 : EReal))
      (lam := lam) hconv hlam x
  have hrewrite :
      extendedIndicator (lam • C) x = extendedIndicator C (lam⁻¹ • x) := by
    simpa using
      (extendedIndicator_smul_image (C := C) (lam := lam) (x := x) (ne_of_gt hlam))
  by_cases hx : lam⁻¹ • x ∈ C
  · have hval : extendedIndicator C (lam⁻¹ • x) = (0 : EReal) := by
      exact extendedIndicator_of_mem hx
    calc
      rightScalarMultiple (fun y => extendedIndicator C y + (1 : EReal)) lam x =
          ((lam : Real) : EReal) * (extendedIndicator C (lam⁻¹ • x) + (1 : EReal)) := by
            simpa using hmul
      _ = (lam : EReal) := by simp [hval]
      _ = extendedIndicator C (lam⁻¹ • x) + (lam : EReal) := by simp [hval]
      _ = extendedIndicator (lam • C) x + (lam : EReal) := by
            simp [hrewrite]
      _ = extendedIndicator ((fun y => lam • y) '' C) x + (lam : EReal) := by
            rfl
  · have hval : extendedIndicator C (lam⁻¹ • x) = (⊤ : EReal) := by
      exact extendedIndicator_of_not_mem hx
    calc
      rightScalarMultiple (fun y => extendedIndicator C y + (1 : EReal)) lam x =
          ((lam : Real) : EReal) * (extendedIndicator C (lam⁻¹ • x) + (1 : EReal)) := by
            simpa using hmul
      _ = (⊤ : EReal) := by
            calc
              ((lam : Real) : EReal) * (extendedIndicator C (lam⁻¹ • x) + (1 : EReal)) =
              ((lam : Real) : EReal) * ((⊤ : EReal) + (1 : EReal)) := by
                    simp [hval]
              _ = ((lam : Real) : EReal) * (⊤ : EReal) := by
                    have htop : (⊤ : EReal) + (1 : EReal) = (⊤ : EReal) := by
                      simpa using (EReal.top_add_coe (1 : ℝ))
                    simp [htop]
              _ = (⊤ : EReal) := by
                    simpa using (EReal.coe_mul_top_of_pos hlam)
      _ = extendedIndicator C (lam⁻¹ • x) + (lam : EReal) := by
            simp [hval]
      _ = extendedIndicator (lam • C) x + (lam : EReal) := by
            simp [hrewrite]
      _ = extendedIndicator ((fun y => lam • y) '' C) x + (lam : EReal) := by
            rfl

/-- For `lam = 0`, the right scalar multiple of `extendedIndicator C + 1` is an indicator. -/
lemma rightScalarMultiple_extendedIndicator_add_one_zero {n : Nat} {C : Set (Fin n → Real)}
    (hCne : C.Nonempty) (hCconv : Convex ℝ C) (x : Fin n → Real) :
    rightScalarMultiple (fun y => extendedIndicator C y + (1 : EReal)) 0 x =
      extendedIndicator ((fun y => (0 : Real) • y) '' C) x + (0 : EReal) := by
  classical
  have hconv :
      ConvexFunctionOn (Set.univ : Set (Fin n → Real))
        (fun y => extendedIndicator C y + (1 : EReal)) :=
    convexFunctionOn_extendedIndicator_add_const (C := C) hCne hCconv 1
  have hfinite :
      ∃ y, (fun y => extendedIndicator C y + (1 : EReal)) y ≠ (⊤ : EReal) := by
    rcases hCne with ⟨y, hyC⟩
    refine ⟨y, ?_⟩
    simpa [extendedIndicator_of_mem hyC] using (EReal.coe_ne_top (1 : Real))
  have hzero_fun :
      rightScalarMultiple (fun y => extendedIndicator C y + (1 : EReal)) 0 =
        extendedIndicator ({0} : Set (Fin n → Real)) :=
    rightScalarMultiple_zero_eq_extendedIndicator
      (f := fun y => extendedIndicator C y + (1 : EReal)) hconv hfinite
  have hzero :
      rightScalarMultiple (fun y => extendedIndicator C y + (1 : EReal)) 0 x =
        extendedIndicator ({0} : Set (Fin n → Real)) x := by
    simpa using congrArg (fun f => f x) hzero_fun
  have himage :
      (fun y => (0 : Real) • y) '' C = ({0} : Set (Fin n → Real)) := by
    have hconst :
        (fun y => (0 : Real) • y) =
          (fun _ : Fin n → Real => (0 : Fin n → Real)) := by
      funext y
      simp
    simpa [hconst] using
      (Set.Nonempty.image_const (s := C) hCne (a := (0 : Fin n → Real)))
  calc
    rightScalarMultiple (fun y => extendedIndicator C y + (1 : EReal)) 0 x =
        extendedIndicator ({0} : Set (Fin n → Real)) x := hzero
    _ = extendedIndicator ((fun y => (0 : Real) • y) '' C) x := by
        rw [himage]
    _ = extendedIndicator ((fun y => (0 : Real) • y) '' C) x + (0 : EReal) := by
        simp

/-- Nonnegative scalars give the explicit indicator formula. -/
lemma rightScalarMultiple_extendedIndicator_add_one_nonneg {n : Nat} {C : Set (Fin n → Real)}
    (hCne : C.Nonempty) (hCconv : Convex ℝ C) {lam : Real} (hlam : 0 ≤ lam)
    (x : Fin n → Real) :
    rightScalarMultiple (fun y => extendedIndicator C y + (1 : EReal)) lam x =
      extendedIndicator ((fun y => lam • y) '' C) x + ((lam : Real) : EReal) := by
  by_cases h0 : lam = 0
  · subst h0
    simpa using rightScalarMultiple_extendedIndicator_add_one_zero (C := C) hCne hCconv x
  · have hpos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm h0)
    simpa using
      (rightScalarMultiple_extendedIndicator_add_one_pos (C := C) hCne hCconv
        (lam := lam) hpos x)

/-- For a nonempty convex set `C`, the infimum of nonnegative right scalar multiples of
its extended indicator shifted by one, evaluated at `x`, is the extended-real infimum
of the nonnegative scales whose scaled image of `C` contains `x`. -/
lemma sInf_rightScalarMultiple_add_one_eq_sInf_scales {n : Nat} {C : Set (Fin n → ℝ)}
    (hCne : C.Nonempty) (hCconv : Convex ℝ C) :
    ∀ x : Fin n → ℝ,
      sInf {z : EReal | ∃ lam : ℝ, 0 ≤ lam ∧
        z = rightScalarMultiple (fun y => extendedIndicator C y + (1 : EReal)) lam x} =
        sInf ((fun r : ℝ => (r : EReal)) ''
          {r : ℝ | 0 ≤ r ∧ x ∈ (fun y => r • y) '' C}) := by
  intro x
  let S : Set EReal := {z | ∃ lam : ℝ, 0 ≤ lam ∧
    z = rightScalarMultiple (fun y => extendedIndicator C y + (1 : EReal)) lam x}
  let T : Set EReal := (fun r : ℝ => (r : EReal)) ''
    {r : ℝ | 0 ≤ r ∧ x ∈ (fun y => r • y) '' C}
  change sInf S = sInf T
  refine le_antisymm (sInf_le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨r, ⟨hr, hx⟩, rfl⟩
    refine ⟨r, hr, ?_⟩
    rw [rightScalarMultiple_extendedIndicator_add_one_nonneg hCne hCconv hr x,
      extendedIndicator_of_mem hx, zero_add]
  · rintro _ ⟨r, hr, rfl⟩
    rw [rightScalarMultiple_extendedIndicator_add_one_nonneg hCne hCconv hr x]
    by_cases hx : x ∈ (fun y => r • y) '' C
    · rw [extendedIndicator_of_mem hx, zero_add]
      exact sInf_le ⟨r, ⟨hr, hx⟩, rfl⟩
    · rw [extendedIndicator_of_not_mem hx, EReal.top_add_coe]
      exact le_top

/-- For a function with nonempty epigraph and a nonnegative scalar `lam`, the right scalar
multiple at `lam • x` equals `lam` times the value of the function at `x`. -/
lemma rightScalarMultiple_smul_eq {n : Nat} {f : (Fin n → Real) → EReal} {lam : Real}
    (hne : Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) f))
    {x : Fin n → Real} (hlam : 0 ≤ lam) :
    rightScalarMultiple f lam (lam • x) = (lam : EReal) * f x := by
  by_cases hzero : lam = 0
  · subst lam
    simpa using rightScalarMultiple_zero_eval hne ((0 : Real) • x)
  · have hpos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hzero)
    have hsmul : lam⁻¹ • (lam • x) = x := by
      simp [smul_smul, hzero]
    simpa only [rightScalarMultiple, hsmul] using
      (sInf_fiber_smul_eq (f := f) hpos (lam • x))

/-- The scaled epigraph of `f` consists of triples whose scale is nonnegative and whose
extended-real height bounds the right scalar multiple at that scale. -/
def rightScalarMultipleEpigraph {n : Nat} (f : (Fin n → ℝ) → EReal) :
    Set (ℝ × (Fin n → ℝ) × EReal) :=
  {p | 0 ≤ p.1 ∧ rightScalarMultiple f p.1 p.2.1 ≤ p.2.2}

/-- Membership in the scaled epigraph is equivalent to nonnegativity of the scale and
the right scalar multiple inequality at the given point and height. -/
theorem mem_rightScalarMultipleEpigraph {n : Nat} {f : (Fin n → ℝ) → EReal}
    {lam : ℝ} {x : Fin n → ℝ} {μ : EReal} :
    (lam, x, μ) ∈ rightScalarMultipleEpigraph f ↔
      0 ≤ lam ∧ rightScalarMultiple f lam x ≤ μ :=
  Iff.rfl

/-- The right scalar multiple of a convex function at scale one equals the original function. -/
lemma rightScalarMultiple_one_eq {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f) :
    ∀ x : Fin n → Real, rightScalarMultiple f (1 : Real) x = f x := by
  intro x
  simpa using rightScalarMultiple_pos (f := f) (lam := (1 : Real))
    (_hf := hf) (hlam := zero_lt_one) (x := x)

private lemma exists_mu1_mu2_of_ge_sum {n : Nat} {f1 f2 : (Fin n → Real) → EReal}
    (hf1 : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f1)
    (hf2 : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f2)
    {x : Fin n → Real} {μ : EReal} (hle : f1 x + f2 x ≤ μ) :
    ∃ μ1 μ2 : EReal, μ = μ1 + μ2 ∧ f1 x ≤ μ1 ∧ f2 x ≤ μ2 := by
  classical
  by_cases htop : f1 x = ⊤
  · have hbot2 : f2 x ≠ (⊥ : EReal) := hf2.2.2 x (by simp)
    have hsum : f1 x + f2 x = ⊤ := by
      simpa [htop] using (EReal.top_add_of_ne_bot (h := hbot2))
    have hmu : μ = ⊤ := by
      apply (top_le_iff).1
      simpa [hsum] using hle
    refine ⟨⊤, f2 x, ?_, ?_, ?_⟩
    · simpa [hmu] using (EReal.top_add_of_ne_bot (h := hbot2)).symm
    · simp [htop]
    · rfl
  · have hnotbot : f1 x ≠ (⊥ : EReal) := hf1.2.2 x (by simp)
    cases h1 : f1 x with
    | bot =>
        exfalso
        exact hnotbot h1
    | top =>
        exfalso
        exact htop h1
    | coe r =>
        refine ⟨f1 x, μ - f1 x, ?_, ?_, ?_⟩
        · have hsum : (r : EReal) + (μ - r) = μ := by
            have h := (EReal.sub_add_cancel (a := μ) (b := r))
            simpa [add_comm] using h
          have hsum' : f1 x + (μ - f1 x) = μ := by
            simpa [h1] using hsum
          exact hsum'.symm
        · simp [h1]
        · have hle' : f2 x + (r : EReal) ≤ μ := by
            simpa [h1, add_comm, add_left_comm, add_assoc] using hle
          have hb : (r : EReal) ≠ ⊥ ∨ μ ≠ ⊥ := Or.inl (by simp)
          have ht : (r : EReal) ≠ ⊤ ∨ μ ≠ ⊤ := Or.inl (by simp)
          have hle'' : f2 x ≤ μ - (r : EReal) := (EReal.le_sub_iff_add_le hb ht).2 hle'
          have hle''' : f2 x ≤ μ - f1 x := by
            simpa [h1] using hle''
          exact hle'''

private lemma mem_unitScaleSumSlice_iff {n : Nat} {f1 f2 : (Fin n → Real) → EReal}
    (hf1 : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f1)
    (hf2 : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f2) :
    let K1 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f1
    let K2 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f2
    let K : Set (ℝ × (Fin n → Real) × EReal) :=
      { p | let lam := p.1; let x := p.2.1; let μ := p.2.2;
            ∃ μ1 μ2 : EReal, μ = μ1 + μ2 ∧
              (lam, x, μ1) ∈ K1 ∧ (lam, x, μ2) ∈ K2 }
    let F : Set ((Fin n → Real) × EReal) :=
      { p | ((1 : ℝ), p.1, p.2) ∈ K }
    ∀ {x : Fin n → Real} {μ : EReal}, (x, μ) ∈ F ↔ f1 x + f2 x ≤ μ := by
  classical
  simp [rightScalarMultipleEpigraph, rightScalarMultiple_one_eq (hf := hf1.1),
    rightScalarMultiple_one_eq (hf := hf2.1)]
  intro x μ
  constructor
  · rintro ⟨μ1, μ2, hμ, hμ1, hμ2⟩
    have hsum : f1 x + f2 x ≤ μ1 + μ2 := add_le_add hμ1 hμ2
    simpa [hμ] using hsum
  · intro hle
    rcases
        exists_mu1_mu2_of_ge_sum (hf1 := hf1) (hf2 := hf2) (x := x) (μ := μ) hle with
      ⟨μ1, μ2, hμ, hμ1, hμ2⟩
    exact ⟨μ1, μ2, hμ, hμ1, hμ2⟩

/-- Adding heights in the two scaled epigraphs at a common spatial point and taking the
infimum at scale one gives the pointwise sum of two proper convex functions. -/
theorem sum_eq_inf_unitScaleEpigraphSum {n : Nat} {f1 f2 : (Fin n → Real) → EReal}
    (hf1 : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f1)
    (hf2 : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f2) :
    let K1 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f1
    let K2 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f2
    let K : Set (ℝ × (Fin n → Real) × EReal) :=
      { p | let lam := p.1; let x := p.2.1; let μ := p.2.2;
            ∃ μ1 μ2 : EReal, μ = μ1 + μ2 ∧
              (lam, x, μ1) ∈ K1 ∧ (lam, x, μ2) ∈ K2 }
    let F : Set ((Fin n → Real) × EReal) :=
      { p | ((1 : ℝ), p.1, p.2) ∈ K }
    let f : (Fin n → Real) → EReal :=
      fun x => sInf { μ : EReal | (x, μ) ∈ F }
    f = fun x => f1 x + f2 x := by
  funext x
  trans sInf (Set.Ici (f1 x + f2 x))
  · exact congrArg sInf (Set.ext (fun μ => mem_unitScaleSumSlice_iff hf1 hf2
      (x := x) (μ := μ)))
  · exact csInf_Ici

private lemma mem_unitScaleIntersectionSlice_iff {n : Nat} {f1 f2 : (Fin n → Real) → EReal}
    (hf1 : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f1)
    (hf2 : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f2) :
    let K1 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f1
    let K2 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f2
    let K : Set (ℝ × (Fin n → Real) × EReal) :=
      { p | let lam := p.1; let x := p.2.1; let μ := p.2.2;
            (lam, x, μ) ∈ K1 ∧ (lam, x, μ) ∈ K2 }
    let F : Set ((Fin n → Real) × EReal) :=
      { p | ((1 : ℝ), p.1, p.2) ∈ K }
    ∀ {x : Fin n → Real} {μ : EReal}, (x, μ) ∈ F ↔ f1 x ≤ μ ∧ f2 x ≤ μ := by
  classical
  simp [rightScalarMultipleEpigraph, rightScalarMultiple_one_eq (hf := hf1.1),
    rightScalarMultiple_one_eq (hf := hf2.1), and_left_comm, and_comm]

private lemma mem_unitScaleIntersectionSlice_iff_max_le {n : Nat} {f1 f2 : (Fin n → Real) → EReal}
    (hf1 : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f1)
    (hf2 : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f2) :
    let K1 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f1
    let K2 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f2
    let K : Set (ℝ × (Fin n → Real) × EReal) :=
      { p | let lam := p.1; let x := p.2.1; let μ := p.2.2;
            (lam, x, μ) ∈ K1 ∧ (lam, x, μ) ∈ K2 }
    let F : Set ((Fin n → Real) × EReal) :=
      { p | ((1 : ℝ), p.1, p.2) ∈ K }
    ∀ {x : Fin n → Real} {μ : EReal}, (x, μ) ∈ F ↔ max (f1 x) (f2 x) ≤ μ := by
  intro K1 K2 K F x μ
  exact (mem_unitScaleIntersectionSlice_iff hf1 hf2 (x := x) (μ := μ)).trans max_le_iff.symm

/-- The infimum of the heights in the scale-one slice of the intersection of the scaled
epigraphs of two proper convex functions equals their pointwise maximum. -/
theorem max_eq_inf_unitScaleEpigraphInter {n : Nat} {f1 f2 : (Fin n → Real) → EReal}
    (hf1 : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f1)
    (hf2 : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f2) :
    let K1 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f1
    let K2 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f2
    let K : Set (ℝ × (Fin n → Real) × EReal) :=
      { p | let lam := p.1; let x := p.2.1; let μ := p.2.2;
            (lam, x, μ) ∈ K1 ∧ (lam, x, μ) ∈ K2 }
    let F : Set ((Fin n → Real) × EReal) :=
      { p | ((1 : ℝ), p.1, p.2) ∈ K }
    let f : (Fin n → Real) → EReal :=
      fun x => sInf { μ : EReal | (x, μ) ∈ F }
    f = fun x => max (f1 x) (f2 x) := by
  funext x
  trans sInf (Set.Ici (max (f1 x) (f2 x)))
  · exact congrArg sInf (Set.ext (fun μ => mem_unitScaleIntersectionSlice_iff_max_le hf1 hf2
      (x := x) (μ := μ)))
  · exact csInf_Ici

/-- For a convex function, the real epigraph of its positive right scalar multiple is the
scaled real epigraph. -/
lemma epigraph_rightScalarMultiple_eq_smul {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    {lam : Real} (hlam : 0 < lam) :
    epigraph (Set.univ : Set (Fin n → Real)) (rightScalarMultiple f lam) =
      (fun p : (Fin n → Real) × Real => lam • p) ''
        epigraph (Set.univ : Set (Fin n → Real)) f := by
  ext p
  rcases p with ⟨x, μ⟩
  constructor
  · intro hp
    have hle :
        rightScalarMultiple f lam x ≤ (μ : EReal) :=
      (mem_epigraph_univ_iff (f := rightScalarMultiple f lam)).1 hp
    have hmul :
        (lam : EReal) * f (lam⁻¹ • x) ≤ (μ : EReal) := by
      simpa [rightScalarMultiple_pos (f := f) (lam := lam) hf hlam x] using hle
    have hpos' : 0 < (lam⁻¹ : Real) := inv_pos.mpr hlam
    have hmul' :=
      ereal_mul_le_mul_of_pos_left_general (t := (lam⁻¹ : Real)) (ht := hpos') hmul
    have hle'' : f (lam⁻¹ • x) ≤ ((lam⁻¹ : Real) : EReal) * (μ : EReal) := by
      rwa [mul_left_comm ((lam⁻¹ : Real) : EReal),
        EReal.coe_mul_coe_inv_mul_cancel_of_pos hlam] at hmul'
    have hle' : f (lam⁻¹ • x) ≤ ((μ / lam : Real) : EReal) := by
      have hle''' : f (lam⁻¹ • x) ≤ ((μ * lam⁻¹ : Real) : EReal) := by
        simpa [mul_comm] using hle''
      simpa [div_eq_mul_inv] using hle'''
    exact (mem_image_smul_epigraph_iff (f := f) (lam := lam) hlam).2 hle'
  · intro hp
    have hle' :
        f (lam⁻¹ • x) ≤ ((μ / lam : Real) : EReal) :=
      (mem_image_smul_epigraph_iff (f := f) (lam := lam) hlam).1 hp
    have hmul' :=
      ereal_mul_le_mul_of_pos_left_general (t := lam) (ht := hlam) hle'
    have hmul :
        (lam : EReal) * f (lam⁻¹ • x) ≤ (μ : EReal) := by
      have hmul'' :
          (lam : EReal) * f (lam⁻¹ • x) ≤ (lam : EReal) * ((μ * lam⁻¹ : Real) : EReal) := by
        simpa [div_eq_mul_inv] using hmul'
      have hright :
          (lam : EReal) * ((μ * lam⁻¹ : Real) : EReal) = (μ : EReal) := by
        rw [mul_comm μ, EReal.coe_mul, EReal.coe_mul_coe_inv_mul_cancel_of_pos hlam]
      calc
        (lam : EReal) * f (lam⁻¹ • x) ≤ (lam : EReal) * ((μ * lam⁻¹ : Real) : EReal) := hmul''
        _ = (μ : EReal) := hright
    have hle :
        rightScalarMultiple f lam x ≤ (μ : EReal) := by
      simpa [rightScalarMultiple_pos (f := f) (lam := lam) hf hlam x] using hmul
    exact (mem_epigraph_univ_iff (f := rightScalarMultiple f lam)).2 hle

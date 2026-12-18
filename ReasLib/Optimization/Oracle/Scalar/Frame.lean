/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex functions with two fixed affine tails

Normalize the intersection of the tails to the origin and the left slope to
`-1`. A smaller interval may be substituted if its left tail agrees with the
old one and its right tail crosses the old right tail between the two right
endpoints. This operation preserves exact values outside the old interval.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Scalar

/-- The live interval is `[-a,b]`, with respective outer slopes `-1,r`. -/
structure Frame where
  a : ℝ
  b : ℝ
  r : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hr : 0 < r

namespace Frame

variable {s t : Frame} {f : ℝ → ℝ} {c d x : ℝ}

def base (s : Frame) (x : ℝ) := max (-x) (s.r*x)

/-- A family member is convex with fixed tails. The slope bounds are
stored to keep the Lipschitz estimate explicit through all changes of scale. -/
structure Fits (s : Frame) (f : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ Set.univ f
  lower : ∀ x, s.base x ≤ f x
  outside : ∀ x, x ≤ -s.a ∨ s.b ≤ x → f x = s.base x
  slopes : ∀ x y, x ≤ y → -(y-x) ≤ f y-f x ∧ f y-f x ≤ s.r*(y-x)

theorem base_fits (s : Frame) : s.Fits s.base := by
  have hl : ConvexOn ℝ Set.univ (fun x : ℝ => -x) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have hr : ConvexOn ℝ Set.univ (fun x : ℝ => s.r*x) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  refine ⟨hl.sup hr, fun _ => le_rfl, fun _ _ => rfl, ?_⟩
  intro x y h
  have hs := mul_le_mul_of_nonneg_left h s.hr.le
  unfold base
  constructor
  · rw [le_sub_comm]
    apply max_le
    · linarith only [le_max_left (-y) (s.r*y)]
    · linarith only [h, hs, le_max_right (-y) (s.r*y)]
  · rw [sub_le_iff_le_add]
    apply max_le
    · linarith only [h, hs, le_max_left (-x) (s.r*x)]
    · linarith only [le_max_right (-x) (s.r*x)]

/-- Reflection and normalization of both slopes. -/
def flip (s : Frame) : Frame where
  a := s.r*s.b
  b := s.r*s.a
  r := 1/s.r
  ha := mul_nonneg s.hr.le s.hb
  hb := mul_nonneg s.hr.le s.ha
  hr := one_div_pos.mpr s.hr

@[simp] theorem flip_flip (s : Frame) : s.flip.flip = s := by
  have h := s.hr.ne'
  cases s
  simp [flip, *]

theorem base_flip (s : Frame) (x : ℝ) : s.flip.base (-s.r*x) = s.base x := by
  have h := s.hr
  unfold base
  simp only [flip, neg_mul, neg_neg, mul_neg]
  rw [max_comm]
  congr 1
  field_simp

theorem Fits.reflect (hf : s.flip.Fits f) :
    s.Fits (fun x => f (-s.r*x)) := by
  have hr := s.hr
  refine ⟨⟨convex_univ, ?_⟩, ?_, ?_, ?_⟩
  · intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    rw [show -s.r * (a*x+b*y) = a • (-s.r*x) + b • (-s.r*y) by
      simp only [smul_eq_mul]; ring]
    exact hf.convex.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  · intro x
    rw [← base_flip]
    exact hf.lower _
  · intro x hx
    rw [← base_flip]
    apply hf.outside
    simp only [flip]
    rw [neg_mul]
    rcases hx with h|h
    · right
      linarith only [mul_le_mul_of_nonneg_left h hr.le]
    · exact Or.inl (neg_le_neg (mul_le_mul_of_nonneg_left h hr.le))
  · intro x y hxy
    have h := hf.slopes (-s.r*y) (-s.r*x) (mul_le_mul_of_nonpos_left hxy (by linarith))
    have he : s.flip.r * (-s.r*x - -s.r*y) = y - x := by
      simp only [flip]
      field_simp
      ring
    rw [he] at h
    constructor <;> linarith only [h.1,h.2]

theorem reflect_mem {z : ℝ} (hz : z ∈ Set.Icc (-s.flip.a) s.flip.b) :
    z/(-s.r) ∈ Set.Icc (-s.a) s.b := by
  have hn : -s.r < 0 := neg_neg_of_pos s.hr
  simp only [Set.mem_Icc,flip] at hz
  rw [Set.mem_Icc, le_div_iff_of_neg hn, div_le_iff_of_neg hn]
  constructor <;> linarith only [hz.1,hz.2]

/-- The new interval has scale `c` and is centered at `-d`. -/
structure Placement (s t : Frame) (c d : ℝ) : Prop where
  scale : 0 < c
  slope : t.r ≤ s.r
  left : d + c*t.a ≤ s.a
  right : c*t.b-d ≤ s.b
  active : (s.r-t.r)*(c*t.b-d) ≤ (1+t.r)*d
  fixed : (1+t.r)*d ≤ (s.r-t.r)*s.b

def insert (s : Frame) (c d : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  max (s.r*x) (d+c*f ((x+d)/c))

theorem Placement.mem (hp : Placement s t c d) {z : ℝ} (hz : z ∈ Set.Icc (-t.a) t.b) :
    c*z-d ∈ Set.Icc (-s.a) s.b := by
  constructor
  · linarith only [hp.left, mul_le_mul_of_nonneg_left hz.1 hp.scale.le]
  · linarith only [hp.right, mul_le_mul_of_nonneg_left hz.2 hp.scale.le]

theorem Placement.inside (hp : Placement s t c d) (hf : t.Fits f)
    {z : ℝ} (hz : z ≤ t.b) :
    s.insert c d f (c*z-d) = d+c*f z := by
  have hc := hp.scale
  have hl : t.r*z ≤ f z := (le_max_right _ _).trans (hf.lower z)
  rw [insert, sub_add_cancel, mul_div_cancel_left₀ _ hc.ne']
  apply max_eq_right
  have h := (mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left hz hc.le) (le_refl d))
    (sub_nonneg.mpr hp.slope)).trans hp.active
  linarith only [h, mul_le_mul_of_nonneg_left hl hc.le]

theorem Placement.above (hp : Placement s t c d) (hf : t.Fits f)
    (hx : c*t.b-d ≤ x) :
    s.insert c d f x = max (s.r*x) ((1+t.r)*d + t.r*x) := by
  have hc := hp.scale
  have h : t.b ≤ (x+d)/c := (le_div_iff₀ hc).mpr (by linarith)
  have h0 := t.hb.trans h
  rw [insert, hf.outside _ (Or.inr h), base, max_eq_right
    ((neg_nonpos.mpr h0).trans (mul_nonneg t.hr.le h0))]
  congr 1
  field_simp
  ring

theorem Placement.fits (hp : Placement s t c d) (hf : t.Fits f) :
    s.Fits (s.insert c d f) := by
  have hc := hp.scale
  have hl (x : ℝ) : -x ≤ d+c*f ((x+d)/c) := by
    have hh : -((x+d)/c) ≤ f ((x+d)/c) := (le_max_left _ _).trans (hf.lower _)
    linarith only [mul_le_mul_of_nonneg_left hh hc.le, mul_div_cancel₀ (x+d) hc.ne']
  have hleft : ConvexOn ℝ Set.univ (fun x : ℝ => s.r*x) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have hright : ConvexOn ℝ Set.univ (fun x : ℝ => d+c*f ((x+d)/c)) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    have h := hf.convex.2 (Set.mem_univ ((x+d)/c)) (Set.mem_univ ((y+d)/c)) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    rw [show (a*x+b*y+d)/c = a*((x+d)/c)+b*((y+d)/c) by
      field_simp; linear_combination -d * hab]
    linarith only [mul_le_mul_of_nonneg_left h hc.le,
      congrArg (fun z : ℝ => d*z) hab]
  refine ⟨hleft.sup hright, ?_, ?_, ?_⟩
  · intro x
    rw [insert,base,max_comm]
    exact max_le_max le_rfl (hl x)
  · intro x hx
    rcases hx with h|h
    · have hu : (x+d)/c ≤ -t.a := (div_le_iff₀ hc).mpr (by linarith only [h,hp.left])
      have hu' : (x+d)/c ≤ 0 := by linarith only [hu,t.ha]
      rw [insert,hf.outside _ (Or.inl hu),base, max_eq_left
        ((mul_nonpos_of_nonneg_of_nonpos t.hr.le hu').trans (neg_nonneg.mpr hu'))]
      rw [base, max_comm _ (s.r*x)]
      congr 1
      field_simp
      ring
    · have he := (hp.fixed.trans (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp.slope)))
      have h0 := s.hb.trans h
      rw [hp.above hf (hp.right.trans h), max_eq_left (by linarith only [he]), base,
        max_eq_right ((neg_nonpos.mpr h0).trans (mul_nonneg s.hr.le h0))]
  · intro x y hxy
    have h := hf.slopes ((x+d)/c) ((y+d)/c)
      (div_le_div_of_nonneg_right (by linarith) hc.le)
    have he : c*((y+d)/c - (x+d)/c) = y-x := by field_simp; ring
    have hr := mul_le_mul_of_nonneg_left hxy s.hr.le
    unfold insert
    constructor
    · rw [le_sub_comm]
      apply max_le
      · linarith only [le_max_left (s.r*y) (d+c*f ((y+d)/c)),hr,hxy]
      · linarith only [le_max_right (s.r*y) (d+c*f ((y+d)/c)),he,
          mul_le_mul_of_nonneg_left h.1 hc.le]
    · rw [sub_le_iff_le_add]
      apply max_le
      · linarith only [le_max_left (s.r*x) (d+c*f ((x+d)/c))]
      · linarith only [le_max_right (s.r*x) (d+c*f ((x+d)/c)),
          mul_le_mul_of_nonneg_left h.2 hc.le,congrArg (fun v : ℝ => t.r*v) he,
          mul_le_mul_of_nonneg_right hp.slope (sub_nonneg.mpr hxy)]

end Frame

end ValueAdversary.Scalar

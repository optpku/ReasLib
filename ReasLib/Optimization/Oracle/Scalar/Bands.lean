/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Scalar.Play
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite interval certificates for the scalar adversary

Each row of the strategy table has two thresholds. Outside them an
immediate substitution works. Between them the larger of two affine
lower bounds gives a reply compatible with both directions. The upper
bounds for this common value need only be tested at endpoints.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Scalar

namespace Frame

variable {C : Frame → Prop} {s t u : Frame} {c l h x y d : ℝ}

def need (t : Frame) (c : ℝ) := (1+t.r)*c^2*t.b

def cap (s t : Frame) (c : ℝ) :=
  min ((1+t.r)*(s.a-c^2*t.a)) ((s.r-t.r)*s.b)

private theorem wait_of_bounds (ht : Chosen C t) (hc : 0 < c)
    (hr : t.r ≤ s.r) (hb : c ≤ c^2*(t.r*t.b)) (hx : x ≤ s.b)
    (h₁ : t.need c - x ≤ y) (h₂ : s.r*x ≤ y) (h₃ : y ≤ s.cap t c + t.r*x) :
    Wait C c s x y := by
  have hpos : 0 < 1+t.r := by linarith only [t.hr]
  let d := (y-t.r*x)/(1+t.r)
  have he : (1+t.r)*d = y-t.r*x := mul_div_cancel₀ _ hpos.ne'
  have hfix : (1+t.r)*d ≤ (s.r-t.r)*s.b := by
    linarith only [he,h₃,show s.cap t c ≤ _ from min_le_right _ _]
  have hcut : c^2*t.b-d ≤ x := by
    apply le_of_mul_le_mul_left _ hpos
    unfold need at h₁
    linarith only [he,h₁]
  refine ⟨t,d,ht,⟨by positivity,hr,?_,hcut.trans hx,?_,hfix⟩,hcut,hb,?_⟩
  · apply le_of_mul_le_mul_left _ hpos
    linarith only [he,h₃,show s.cap t c ≤ _ from min_le_left _ _]
  · apply le_trans (mul_le_mul_of_nonneg_left hcut (sub_nonneg.mpr hr))
    linarith only [he,h₂]
  · rw [reply,he, sub_add_cancel, max_eq_right h₂]

/-- One central interval. We impose a second-order (two-call) budget on
both children and four endpoint tests on their affine costs. -/
structure Tests (s t u : Frame) (c l h : ℝ) : Prop where
  leftSlope : t.r ≤ s.r
  rightSlope : u.r ≤ s.flip.r
  leftValue : c ≤ c^2*(t.r*t.b)
  rightValue : c ≤ c^2*(u.r*u.b)
  low : -s.a ≤ l
  high : h ≤ s.b
  ll : t.need c - l ≤ s.cap t c + t.r*l
  lr : t.need c - l ≤ s.flip.cap u c + u.r*(-s.r*l)
  rl : u.need c - -s.r*h ≤ s.cap t c + t.r*h
  rr : u.need c - -s.r*h ≤ s.flip.cap u c + u.r*(-s.r*h)

def Band (C : Frame → Prop) (c : ℝ) (s : Frame) (l h : ℝ) : Prop :=
  ∀ x, l ≤ x → x ≤ h → ∃ y, Wait C c s x y ∧ Wait C c s.flip (-s.r*x) y

theorem band (hc : 0 < c) (ht : Chosen C t) (hu : Chosen C u) (a : Tests s t u c l h) :
    Band C c s l h := by
  intro x hx hy
  let y := max (t.need c - x) (u.need c - -s.r*x)
  have hl : t.need c-x ≤ y := le_max_left _ _
  have hr : u.need c- -s.r*x ≤ y := le_max_right _ _
  have hm : u.r*s.r ≤ 1 := (le_div_iff₀ s.hr).mp a.rightSlope
  have hrl := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr a.leftSlope)
  have hrr := mul_le_mul_of_nonneg_left hy (mul_nonneg (add_nonneg zero_le_one u.hr.le) s.hr.le)
  have hlr := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hm)
  have hnr : -s.r*x ≤ s.flip.b := by
    change -s.r*x ≤ s.r*s.a
    linarith only [mul_le_mul_of_nonneg_left (a.low.trans hx) s.hr.le]
  have ht0 : 0 ≤ t.need c := mul_nonneg
    (mul_nonneg (add_nonneg zero_le_one t.hr.le) (sq_nonneg _)) t.hb
  have hu0 : 0 ≤ u.need c := mul_nonneg
    (mul_nonneg (add_nonneg zero_le_one u.hr.le) (sq_nonneg _)) u.hb
  refine ⟨y,wait_of_bounds ht hc a.leftSlope a.leftValue (hy.trans a.high) hl
    (by linarith only [hu0,hr]) ?_,
    wait_of_bounds hu hc a.rightSlope a.rightValue hnr hr (by
      rw [show s.flip.r*(-s.r*x) = -x by
        change 1/s.r * _ = _
        have h := s.hr
        field_simp]
      linarith only [hl, ht0]) ?_⟩
  · exact max_le (by linarith only [a.ll,hx,mul_le_mul_of_nonneg_left hx t.hr.le])
      (by linarith only [a.rl,hrl])
  · exact max_le (by linarith only [a.lr,hlr])
      (by linarith only [a.rr,hrr])

theorem Band.join {m : ℝ} (a : Band C c s l m) (b : Band C c s m h) :
    Band C c s l h := by
  intro x hx hy
  rcases le_total x m with h|h
  · exact a x hx h
  · exact b x h hy

theorem single (ht : Chosen C t) (d : ℝ)
    (hp : Placement s t c d) (hx : c*t.b-d ≤ x) : Single C c s x :=
  ⟨t,d,ht,hp,hx⟩

theorem Single.mono (h : Single C c s x) (hxy : x ≤ y) : Single C c s y := by
  obtain ⟨t,d,ht,hp,hx⟩ := h
  exact ⟨t,d,ht,hp,hx.trans hxy⟩

/-- A final line with positive slope `r` and intersection at `-d`. -/
structure Price (s : Frame) (r d l : ℝ) : Prop where
  pos : 0 < r
  slope : r ≤ s.r
  nonneg : 0 ≤ d
  left : d ≤ s.a
  fixed : (1+r)*d ≤ (s.r-r)*s.b
  amount : 1 ≤ r*(l+d)

theorem Price.final {r : ℝ} (a : Price s r d l) (h : l ≤ x) : Final s x := by
  let t : Frame := ⟨0,0,r,le_rfl,le_rfl,a.pos⟩
  have ht : 0 ≤ x+d := nonneg_of_mul_nonneg_right
    (zero_le_one.trans (a.amount.trans
      (mul_le_mul_of_nonneg_left (add_le_add_left h _) a.pos.le))) a.pos
  refine ⟨t,d,⟨zero_lt_one,a.slope,?_,?_,?_,a.fixed⟩,?_,?_⟩
  · simpa [t] using a.left
  · change 1 * 0 - d ≤ s.b
    linarith only [a.nonneg,s.hb]
  · have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr a.slope)
      (show 1*t.b-d ≤ 0 by simpa [t] using a.nonneg)
    exact hh.trans (mul_nonneg (add_nonneg zero_le_one a.pos.le) a.nonneg)
  · change 1 * 0 - d ≤ x
    linarith
  · exact a.amount.trans (mul_le_mul_of_nonneg_left (add_le_add_left h _) a.pos.le)

theorem cover (e r d r' d' l h : ℝ)
    (f : Price s r d e) (g : Price s.flip r' d' (-s.r*e))
    (hi : Single C c s h) (lo : Single C c s.flip (-s.r*l))
    (mid : Band C c s l h) :
    Covered C c s := by
  constructor
  · intro x
    rcases le_total e x with h|h
    · exact Or.inl (f.final h)
    · exact Or.inr (g.final (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr s.hr.le)))
  · intro x
    rcases le_total h x with a|a
    · exact Or.inl (hi.mono a)
    rcases le_total x l with b|b
    · exact Or.inr (Or.inl (lo.mono (mul_le_mul_of_nonpos_left b (neg_nonpos.mpr s.hr.le))))
    exact Or.inr (Or.inr (mid x b a))

end Frame

end ValueAdversary.Scalar

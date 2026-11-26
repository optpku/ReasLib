module

public import Mathlib.Data.EReal.Operations

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Bounds.Image
import Mathlib.Data.EReal.Inv

public section

namespace EReal

/-- Multiplying on the right by a positive finite extended real preserves strict inequalities. -/
lemma mul_lt_mul_right_of_pos_of_ne_top {a b c : EReal}
    (hc0 : 0 < c) (hc_top : c ≠ ⊤) (hab : a < b) : a * c < b * c := by
  have cancel (x : EReal) : x * c / c = x :=
    (EReal.div_eq_iff (ne_bot_of_gt hc0) hc_top (ne_of_gt hc0)).2 rfl
  apply (EReal.strictMono_div_right_of_pos hc0 hc_top).lt_iff_lt.mp
  simpa only [cancel] using hab

/-- Coercing a greatest real element into `EReal` preserves greatestness
for the coerced image set. -/
lemma isGreatest_image_coe
    {s : Set ℝ}
    {r : ℝ}
    (hr : IsGreatest s r) :
    IsGreatest ((fun x : ℝ ↦ (x : EReal)) '' s) (r : EReal) := by
  -- The real-to-extended-real coercion is strictly monotone, so it preserves greatest elements.
  simpa using (StrictMono.map_isGreatest EReal.coe_strictMono).2 hr

/-- Coercing a least real element into `EReal` preserves leastness for
the coerced image set. -/
lemma isLeast_image_coe
    {s : Set ℝ}
    {r : ℝ}
    (hr : IsLeast s r) :
    IsLeast ((fun x : ℝ ↦ (x : EReal)) '' s) (r : EReal) := by
  -- The same monotonicity argument transports least elements to the `EReal` image.
  simpa using (StrictMono.map_isLeast EReal.coe_strictMono).2 hr

/-- An unbounded-above real set has `EReal` supremum `⊤` after coercion.
-/
lemma sSup_image_coe_eq_top_of_not_bddAbove
    {s : Set ℝ}
    (hs : ¬ BddAbove s) :
    sSup ((fun x : ℝ ↦ (x : EReal)) '' s) = ⊤ := by
  -- Any finite `EReal` threshold is exceeded by a real point because the original set is not
  -- bounded above.
  rw [sSup_eq_top]
  intro q hq
  rcases (EReal.lt_iff_exists_real_btwn).mp hq with ⟨r, hq_lt_r, hr_lt_top⟩
  rcases (not_bddAbove_iff.mp hs) r with ⟨x, hx, hrx⟩
  refine ⟨(x : EReal), ⟨x, hx, rfl⟩, ?_⟩
  have hrxE : (r : EReal) < (x : EReal) := by
    simpa using hrx
  exact hq_lt_r.trans hrxE

/-- An unbounded-below real set has `EReal` infimum `⊥` after coercion.
-/
lemma sInf_image_coe_eq_bot_of_not_bddBelow
    {s : Set ℝ}
    (hs : ¬ BddBelow s) :
    sInf ((fun x : ℝ ↦ (x : EReal)) '' s) = ⊥ := by
  -- Dually, any finite `EReal` threshold above `⊥` is undershot by some real point.
  rw [sInf_eq_bot]
  intro q hq
  rcases (EReal.lt_iff_exists_real_btwn).mp hq with ⟨r, hbot_lt_r, hr_lt_q⟩
  rcases (not_bddBelow_iff.mp hs) r with ⟨x, hx, hxr⟩
  refine ⟨(x : EReal), ⟨x, hx, rfl⟩, ?_⟩
  have hxrE : (x : EReal) < (r : EReal) := by
    simpa using hxr
  exact hxrE.trans hr_lt_q

end EReal

/-- The inequality `⊤ ≤ (r : EReal)` never holds for real `r`. -/
lemma not_top_le_coe (r : Real) : ¬ ((⊤ : EReal) ≤ (r : EReal)) :=
  not_le_of_gt (EReal.coe_lt_top r)

/-- Choose a real bound between an `EReal` value and a real upper bound. -/
lemma ereal_exists_real_between_of_lt {u : EReal} {α : Real} (h : u < (α : EReal)) :
    ∃ μ : Real, u ≤ (μ : EReal) ∧ μ < α := by
  rcases (EReal.lt_iff_exists_real_btwn).1 h with ⟨μ, hμ, hμ'⟩
  refine ⟨μ, le_of_lt hμ, ?_⟩
  exact (EReal.coe_lt_coe_iff).1 hμ'

/-- Strict inequality for convex combinations of real bounds in `EReal`. -/
lemma ereal_convex_combo_lt_of_lt {μ α v β t : Real} (hμ : μ < α) (hv : v < β)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ((1 - t : Real) : EReal) * (μ : EReal) + ((t : Real) : EReal) * (v : EReal) <
      ((1 - t : Real) : EReal) * (α : EReal) + ((t : Real) : EReal) * (β : EReal) := by
  have h1 : (1 - t) * μ < (1 - t) * α := by
    have ht1' : 0 < 1 - t := sub_pos.mpr ht1
    exact mul_lt_mul_of_pos_left hμ ht1'
  have h2 : t * v < t * β := by
    exact mul_lt_mul_of_pos_left hv ht0
  have h : (1 - t) * μ + t * v < (1 - t) * α + t * β := by
    exact add_lt_add h1 h2
  have h' :
      (((1 - t) * μ + t * v : Real) : EReal) <
        (((1 - t) * α + t * β : Real) : EReal) :=
    (EReal.coe_lt_coe_iff).2 h
  simpa [EReal.coe_mul, EReal.coe_add] using h'

/-- An extended real bounded above by every real is `⊥`. -/
lemma ereal_eq_bot_of_le_all_coe {x : EReal}
    (h : ∀ μ : Real, x ≤ (μ : EReal)) : x = (⊥ : EReal) := by
  exact (EReal.eq_bot_iff_forall_lt x).2 fun r =>
    (h (r - 1)).trans_lt (EReal.coe_lt_coe_iff.2 (sub_lt_self r zero_lt_one))

/-- Multiplying by a positive real preserves order against a real upper bound. -/
lemma ereal_mul_le_mul_of_pos_left {t : Real} (ht : 0 < t)
    {x : EReal} {μ : Real} (hx : x ≤ (μ : EReal)) :
    (t : EReal) * x ≤ ((t * μ : Real) : EReal) := by
  rw [EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left hx (EReal.coe_nonneg.mpr ht.le)

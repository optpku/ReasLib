/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.CubicGrowth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction of the cubic estimating inequality to two rays

Use the test vector in the direction opposite to the difference of the
radial dual vectors. Its squared norm is a convex combination of the
squared lengths used for parallel and antiparallel vectors. Cauchy's
inequality and the comparison of power means lift the scalar estimates.
-/

@[expose] public section

noncomputable section

namespace AcceleratedCubic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem combine {p q t u g h X Y : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=1) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hx : X^2 = p*t^2 + q*u^2) (hy : Y^2 = p*g^2+q*h^2) :
    p*(t*g)+q*(u*h) ≤ X*Y ∧ X^3 ≤ p*t^3 + q*u^3 := by
  constructor
  · have hi : 0 ≤ p*q*(t*h-u*g)^2 := by positivity
    have he : (p*(t*g)+q*(u*h))^2 ≤ (X*Y)^2 := by
      rw [mul_pow,hx,hy]
      linarith only [hi]
    exact (le_abs_self _).trans ((sq_le_sq.mp he).trans_eq (abs_of_nonneg (by positivity)))
  · have hi : 0 ≤ p*(t-X)^2*(2*t+X) := by positivity
    have hj : 0 ≤ q*(u-X)^2*(2*u+X) := by positivity
    linarith only [hi,hj,congrArg (X * ·) hx,congrArg (X^3 * ·) hpq]

private theorem weights {D C : ℝ} (h : |C| ≤ D) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p+q=1 ∧ C=(q-p)*D := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  rcases (abs_nonneg C).trans h |>.eq_or_lt with hd|hd
  · exact ⟨0,1,le_rfl,by norm_num,by norm_num,by linarith⟩
  refine ⟨(D-C)/(2*D),(D+C)/(2*D),div_nonneg (by linarith) (by positivity),
    div_nonneg (by linarith) (by positivity),?_,?_⟩ <;> field_simp <;> ring

/-- Cubic radial dual vector, with the common factor three suppressed. -/
def momentum (o v : E) : E := ‖v-o‖ • (v-o)

open CubicGrowth

/-- Difference of two cubic remainders as a function of the test point. -/
theorem remainder_sub (o v w z : E) :
    remainderAt o w z - remainderAt o v z =
      remainderAt o w v + 3 * inner ℝ (momentum o v - momentum o w) (z-v) := by
  simp only [remainderAt, momentum, inner_sub_left, real_inner_smul_left, inner_sub_right]
  ring

/-- Test in the direction opposite to the difference of the two dual vectors. -/
theorem probe {o v w : E} {L β X : ℝ} (hL : 0 ≤ L) (hβ : 0 ≤ β)
    (h : ∀ z, X ≤ L * (remainderAt o w z - remainderAt o v z + β * ‖z-v‖^3))
    {t : ℝ} (ht : 0 ≤ t) :
    X ≤ L * (remainderAt o w v - 3*t*‖momentum o v - momentum o w‖ + β*t^3) := by
  let g := momentum o v - momentum o w
  change X ≤ L * (remainderAt o w v - 3*t*‖g‖ + β*t^3)
  rcases (norm_nonneg g).eq_or_lt with e|e
  · rw [← e]
    have ha := h v
    rw [remainder_sub,sub_self,inner_zero_right,norm_zero] at ha
    linarith only [ha, show 0 ≤ L*β*t^3 by positivity]
  let z := v - (t/‖g‖) • g
  have he : z - v = -((t/‖g‖) • g) := by unfold z; abel
  have hn : ‖z-v‖ = t := by
    rw [he,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ e.ne']
  have hi : inner ℝ g (z-v) = -(t*‖g‖) := by
    rw [he,inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  have hh := h z
  rw [remainder_sub,hn,hi] at hh
  linarith only [hh]

/-- A choice of length for each collinear case bounds every direction
with the same two radii. The interpolation weights also give the actual
signed angle dependence. -/
theorem endpoints {o v w : E} {L β X : ℝ} (hL : 0 ≤ L) (hβ : 0 ≤ β)
    (h : ∀ z, X ≤ L * (remainderAt o w z - remainderAt o v z + β * ‖z-v‖^3)) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p+q=1 ∧
      inner ℝ (v-o) (w-o) = (q-p)* (‖v-o‖ * ‖w-o‖) ∧
      ∀ t u : ℝ, 0 ≤ t → 0 ≤ u →
      X ≤ L * (p * (‖v-o‖^3 + 2*‖w-o‖^3 + 3*‖w-o‖^2*‖v-o‖ -
        3*t*(‖v-o‖^2+‖w-o‖^2) + β*t^3) +
        q * (‖v-o‖^3 + 2*‖w-o‖^3 - 3*‖w-o‖^2*‖v-o‖ -
        3*u*|‖v-o‖^2-‖w-o‖^2| + β*u^3)) := by
  obtain ⟨p,q,hp,hq,he,hi⟩ := weights (abs_real_inner_le_norm (v-o) (w-o))
  refine ⟨p,q,hp,hq,he,hi,?_⟩
  intro t u ht hu
  let r := ‖v-o‖
  let s := ‖w-o‖
  let d := ‖momentum o v - momentum o w‖
  have hd : d^2 = p*(r^2+s^2)^2 + q*|r^2-s^2|^2 := by
    unfold d momentum r s
    rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,hi,
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (norm_nonneg _), sq_abs]
    linarith only [congrArg (· * (‖v-o‖^4+‖w-o‖^4)) he]
  have hr : remainderAt o w v =
      p*(r^3 + 2*s^3 + 3*s^2*r)+q*(r^3+2*s^3-3*s^2*r) := by
    unfold remainderAt r s
    rw [show v-w = (v-o) - (w-o) by abel,inner_sub_right,real_inner_self_eq_norm_sq,
      real_inner_comm,hi]
    linarith only [congrArg (· * (‖v-o‖^3+2*‖w-o‖^3)) he]
  let a := Real.sqrt (p*t^2 + q*u^2)
  obtain ⟨h₁,h₂⟩ := combine hp hq he ht hu (Real.sqrt_nonneg _)
    (norm_nonneg _) (Real.sq_sqrt (by positivity)) hd
  refine (probe hL hβ h (show 0 ≤ a from Real.sqrt_nonneg _)).trans
    (mul_le_mul_of_nonneg_left ?_ hL)
  rw [hr]
  unfold a r s at *
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hβ]

/-- Certificates for the two scalar cases. Inputs are the two radii.
The old and new coefficients allow a signed radius charge. -/
structure RadialStep (β a b : ℝ) : Prop where
  opposite (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∃ t : ℝ, 0 ≤ t ∧ (1+a)*r^3 + (2-b)*s^3 + 3*s^2*r ≤
      3*t*(r^2+s^2) - β*t^3
  aligned (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∃ t : ℝ, 0 ≤ t ∧ (1+a)*r^3 + (2-b)*s^3 - 3*s^2*r ≤
      3*t*|r^2-s^2| - β*t^3

theorem RadialStep.bound {o v w : E} {L β a b X : ℝ}
    (step : RadialStep β a b) (hL : 0 ≤ L) (hβ : 0 ≤ β)
    (h : ∀ z, X ≤ L * (remainderAt o w z - remainderAt o v z + β * ‖z-v‖^3)) :
    X ≤ L * (b*‖w-o‖^3 - a*‖v-o‖^3) := by
  obtain ⟨p,q,hp,hq,he,_,hu⟩ := endpoints hL hβ h
  obtain ⟨t,ht,hot⟩ := step.opposite _ _ (norm_nonneg (v-o)) (norm_nonneg (w-o))
  obtain ⟨u,ha,hau⟩ := step.aligned _ _ (norm_nonneg (v-o)) (norm_nonneg (w-o))
  refine (hu t u ht ha).trans (mul_le_mul_of_nonneg_left ?_ hL)
  linarith only [mul_le_mul_of_nonneg_left hot hp, mul_le_mul_of_nonneg_left hau hq,
    congrArg (· * (b*‖w-o‖^3 - a*‖v-o‖^3)) he]

end AcceleratedCubic

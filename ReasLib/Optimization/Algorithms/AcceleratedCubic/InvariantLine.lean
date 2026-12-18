/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.Hessian.Operator
public import ReasLib.Analysis.Convex.FirstOrder.Gradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic Newton steps on a line preserved by the gradient
-/

@[expose] public section

noncomputable section

namespace AcceleratedCubic.Line

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped RealInnerProductSpace Gradient

variable {u x y d o : E}

/-- Vectors supported on a single direction, described by the
annihilator of its orthogonal complement. -/
def Along (u x : E) : Prop := ∀ d, ⟪u,d⟫ = 0 → ⟪x,d⟫ = 0

namespace Along

theorem zero (u : E) : Along u 0 := by intro d _; exact inner_zero_left _

theorem self (u : E) : Along u u := fun _ h => h

theorem add (hx : Along u x) (hy : Along u y) : Along u (x+y) := by
  intro d hd
  rw [inner_add_left,hx _ hd,hy _ hd,add_zero]

theorem sub (hx : Along u x) (hy : Along u y) : Along u (x-y) := by
  intro d hd
  rw [inner_sub_left,hx _ hd,hy _ hd,sub_self]

theorem scale (hx : Along u x) (a : ℝ) : Along u (a • x) := by
  intro d hd
  rw [real_inner_smul_left,hx _ hd,mul_zero]

theorem proj_perp (hu : ‖u‖ = 1) (x : E) : ⟪u,x-⟪u,x⟫ • u⟫ = 0 := by
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
  ring

theorem eq (hx : Along u x) (hu : ‖u‖ = 1) : x = ⟪u,x⟫ • u := by
  have h := proj_perp hu x
  have h₁ := hx _ h
  have h₂ : ⟪x-⟪u,x⟫ • u,x-⟪u,x⟫ • u⟫ = 0 := by
    rw [inner_sub_left,real_inner_smul_left,h₁,h,mul_zero,sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h₂)

theorem neg (hx : Along u x) : Along (-u) x := by
  intro d hd
  rw [inner_neg_left,neg_eq_zero] at hd
  exact hx _ hd

end Along

variable [CompleteSpace E] {f : E → ℝ}

/-- A single invariant line for the gradient field, specified before
running the method. -/
structure Axis (f : E → ℝ) (o u : E) : Prop where
  unit : ‖u‖ = 1
  grad : ∀ x, Along u (x-o) → Along u (∇ f x)

namespace Axis

variable (h : Axis f o u)

include h

theorem move (hx : Along u (x-o)) : Axis f x u := by
  refine ⟨h.unit,fun y hy => h.grad y ?_⟩
  simpa only [sub_add_sub_cancel] using hy.add hx

theorem hess (hf : ContDiff ℝ 2 f) (hx : Along u (x-o)) (hy : Along u y) :
    Along u (hessian f x y) := by
  intro d hd
  let p (t : ℝ) := x+t • y
  have hp : HasDerivAt p y 0 := by
    simpa only [one_smul,id_eq] using (((hasDerivAt_id (0:ℝ)).smul_const y).const_add x)
  have hg : HasFDerivAt (∇ f) (hessian f x) (p 0) := by
    simpa [p,hessian_def] using
      ((hf.contDiffAt (x:=x)).differentiableAt_gradient_of_two.hasFDerivAt)
  have hz := (hg.comp_hasDerivAt _ hp).inner ℝ (hasDerivAt_const (0:ℝ) d)
  have he : (fun t => ⟪((∇ f) ∘ p) t,d⟫) = fun _ => (0:ℝ) := by
    funext t
    apply h.grad (p t) _ d hd
    simpa only [p,add_sub_right_comm] using hx.add (hy.scale t)
  rw [he] at hz
  simpa using hz.unique (hasDerivAt_const (0:ℝ) (0:ℝ))

/-- A cubic Newton displacement from the line lies on the same line. -/
theorem step (hf : ContDiff ℝ 2 f) (hc : ConvexOn ℝ Set.univ f) (hx : Along u (x-o))
    {a : ℝ} (ha : 0 < a)
    (hg : ∇ f x + hessian f x (y-x) = -((a*‖y-x‖) • (y-x))) :
    Along u (y-o) := by
  let v := ⟪u,y-x⟫ • u
  let w := y-x-v
  have hw : ⟪u,w⟫ = 0 := Along.proj_perp h.unit _
  have hv : Along u v := (Along.self _).scale _
  have hq := ((convexOn_iff_hessian_quadratic_form_nonneg
    isOpen_univ convex_univ hf.contDiffOn).mp hc) x (Set.mem_univ _) w
  have he := congrArg (fun z => ⟪z,w⟫) hg
  change ⟪∇ f x + hessian f x (y-x),w⟫ = ⟪-((a*‖y-x‖) • (y-x)),w⟫ at he
  have hz : y-x = w+v := (sub_add_cancel (y-x) v).symm
  rw [hz,map_add,inner_add_left,inner_add_left,inner_neg_left,real_inner_smul_left,
    inner_add_left,hv _ hw,h.grad _ hx _ hw,h.hess hf hx hv _ hw,real_inner_self_eq_norm_sq] at he
  have hh : w = 0 := by
    by_contra hn
    have hyx : 0 < ‖w+v‖ := norm_pos_iff.mpr (by
      intro h'
      rw [← hz] at h'
      exact hn (by simp [w,v,h']))
    have hw' := norm_pos_iff.mpr hn
    linarith only [he,hq,show 0 < a*‖w+v‖*‖w‖^2 by positivity]
  rw [← sub_add_sub_cancel y x o,hz,hh,zero_add]
  exact hv.add hx

end Axis

end AcceleratedCubic.Line

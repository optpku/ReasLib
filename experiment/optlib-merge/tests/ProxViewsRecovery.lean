import ReasLib.Optimization.Proximal.Real.Basic
import ReasLib.Analysis.Convex.StrongConvex
import ReasLib.Analysis.Convex.Subdifferential.Within.InnerProduct
import ReasLib.Analysis.Convex.Subdifferential.Within.Real
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import experiment.«optlib-merge».tests.ProxViewsDataRecovery
import experiment.«optlib-merge».tests.SubgradientViewDataRecovery
noncomputable section
open Set InnerProductSpace
namespace OptlibRecovery.ProxViews
open OptlibRecovery.SubgradientView
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {x y₁ y₂ u : E}

theorem prox_unique_of_convex (f : E → ℝ) (x : E) (hfun : ConvexOn ℝ univ f)
    (h₁ : prox_prop f x y₁) (h₂ : prox_prop f x y₂) : y₁ = y₂ := by
  have hs := (hfun.strongConvexOn_add_quadratic (1:ℝ) x).strictConvexOn (by norm_num)
  apply hs.eq_of_isMinOn ?_ ?_ (mem_univ y₁) (mem_univ y₂)
  · simpa only [prox_prop,one_div,div_eq_mul_inv,mul_comm,one_mul] using h₁
  · simpa only [prox_prop,one_div,div_eq_mul_inv,mul_comm,one_mul] using h₂

lemma convex_of_norm_sq {s : Set E} (x : E) (conv: Convex ℝ s) :
    ConvexOn ℝ s (fun (u : E) ↦ ‖u - x‖ ^ 2 / 2) := by
  have h := ConvexOn.smul (show (0:ℝ)≤1/2 by norm_num)
    ((convexOn_dist x conv).pow (fun _ _ => dist_nonneg) 2)
  simpa only [Pi.pow_apply,smul_eq_mul,dist_eq_norm,div_eq_mul_inv,mul_comm,one_mul] using h

lemma Subderivat_eq_SubderivWithinAt_univ (f : E → ℝ) :
    SubderivWithinAt f univ u = SubderivAt f u := by
  rw [SubderivWithinAt_eq,SubderivAt_eq,innerProductSubdifferentialWithinAt_univ]

theorem proximal_shift (a : E) {t : ℝ} (tnz : t ≠ 0) (f : E → ℝ):
    ∀ z : E, prox_prop (fun x ↦ f (t • x + a)) x z ↔
      prox_prop (t ^ 2 • f) (t • x + a) (t • z + a) := by
  intro z
  rw [prox_prop_iff,prox_prop_iff]
  have he := proximal_mapping_scaling_translation f.toEReal t tnz a x
  have hfun : ((t^2:ℝ):EReal) • f.toEReal=(t^2 • f).toEReal := by
    funext u
    simp only [Pi.smul_apply,smul_eq_mul,Function.toEReal,Function.comp_apply,EReal.coe_mul]
  rw [hfun] at he
  change z ∈ prox[fun y => f.toEReal (t • y+a)] x ↔ _
  rw [he]
  constructor
  · rintro ⟨w,hw,heq⟩
    have heq' : t • z+a=w := by
      rw [← heq,smul_inv_smul₀ tnz,sub_add_cancel]
    rwa [heq']
  · intro h
    refine ⟨t • z+a,h,?_⟩
    dsimp only
    rw [add_sub_cancel_right,inv_smul_smul₀ tnz]

theorem proximal_scale {t : ℝ} (tpos : 0 < t) (f : E → ℝ):
    ∀ z : E, prox_prop (fun x ↦ t • f (t⁻¹ • x)) x z ↔
      prox_prop (t⁻¹ • f) (t⁻¹ • x) (t⁻¹ • z) := by
  intro z
  have h := proximal_shift (x:=x) (0:E) (inv_ne_zero tpos.ne') (t • f) z
  have he : (t⁻¹)^2 * t=t⁻¹ := by field_simp
  rw [smul_smul,he] at h
  simpa only [smul_zero,add_zero] using h

theorem proximal_add_linear (a : E) (f : E → ℝ):
    ∀ z : E, prox_prop (fun x ↦ f x + inner ℝ a x) x z ↔
      prox_prop f (x - a) z := by
  intro z
  rw [prox_prop_iff,prox_prop_iff]
  have h := proximal_mapping_quadratic_perturbation f.toEReal 0 (by norm_num) a x
  have he : f.toEReal + (fun u => (((0/2:ℝ)*‖u‖^2+inner ℝ a u:ℝ):EReal))=
      (fun u => f u+inner ℝ a u).toEReal := by
    funext u
    simp only [Pi.add_apply,zero_div,zero_mul,zero_add,Function.toEReal,Function.comp_apply,EReal.coe_add]
  rw [he] at h
  simpa only [EReal.coe_zero,zero_add,inv_one,one_smul] using (Set.ext_iff.mp h z)

theorem proximal_add_sq (a : E) {l : ℝ} (lpos : 0 < l) (f : E → ℝ):
    ∀ z : E, prox_prop (fun x ↦ f x + l / 2 * ‖x - a‖ ^ 2) x z ↔
      prox_prop ((1 / (l + 1)) • f) ((1 / (l + 1)) • (x + l • a)) z := by
  intro z
  rw [prox_prop_iff,prox_prop_iff]
  have h := proximal_mapping_quadratic_perturbation f.toEReal l (by linarith) (-l • a) x
  let F : E→EReal := f.toEReal+fun u=>(((l/2:ℝ)*‖u‖^2+inner ℝ (-l • a) u:ℝ):EReal)
  have he : (fun u=> f u+l/2*‖u-a‖^2).toEReal =
      (fun u => F u+((l/2*‖a‖^2:ℝ):EReal)) := by
    funext u
    change ((f u+l/2*‖u-a‖^2:ℝ):EReal) =
      (f u:EReal)+((l/2*‖u‖^2+inner ℝ (-l • a) u:ℝ):EReal)+((l/2*‖a‖^2:ℝ):EReal)
    rw [← EReal.coe_add,← EReal.coe_add]
    congr 1
    rw [norm_sub_sq_real,real_inner_smul_left,real_inner_comm u a]
    ring
  rw [he,prox_add_const]
  have hf : (((l+1)⁻¹:ℝ):EReal) • f.toEReal = ((1/(l+1)) • f).toEReal := by
    funext u
    simp only [Pi.smul_apply,smul_eq_mul,Function.toEReal,Function.comp_apply,one_div,EReal.coe_mul]
  change z∈prox[F] x ↔ _
  rw [show prox[F] x=prox[(((l+1)⁻¹:ℝ):EReal) • f.toEReal]
      ((l+1)⁻¹ • (x-(-l • a))) from h]
  rw [hf]
  simp only [one_div,neg_smul,sub_neg_eq_add]

end OptlibRecovery.ProxViews

/- Recovery of the twenty scalar Calculation statements at the pinned target version.
Source: optsuite/optlib@5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3.
Headers and section contexts are preserved; original 4.13 type export remains separate.
-/
import ReasLib.Analysis.Calculus.Gradient.SMul
noncomputable section
open Topology InnerProductSpace Set
namespace OptlibRecovery.CalculationSMul
variable {𝕜 F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
variable {f : F → 𝕜} {f' x : F} {L : Filter F} {s : Set F}
local notation "∇" => gradient


section ConstSmulGeneric



-- OPTLIB-0541

theorem HasGradientAtFilter.const_smul (h : HasGradientAtFilter f f' x L) (c : 𝕜) :
    HasGradientAtFilter (fun x => c • f x) ((starRingEnd 𝕜) c • f') x L := by
  exact _root_.HasGradientAtFilter.const_smul h c

-- OPTLIB-0542

theorem HasGradientWithinAt.const_smul (h : HasGradientWithinAt f f' s x) (c : 𝕜) :
    HasGradientWithinAt (fun x => c • f x) ((starRingEnd 𝕜) c • f') s x := by
  exact _root_.HasGradientWithinAt.const_smul h c

-- OPTLIB-0543

theorem HasGradientAt.const_smul (h : HasGradientAt f f' x) (c : 𝕜) :
    HasGradientAt (fun x => c • f x) ((starRingEnd 𝕜) c • f') x := by
  exact _root_.HasGradientAt.const_smul h c

-- OPTLIB-0544

theorem gradient_const_smul (h : DifferentiableAt 𝕜 f x) (c : 𝕜) :
    ∇ (fun y => c • f y) x = (starRingEnd 𝕜) c • ∇ f x := by
  exact _root_.gradient_const_smul h c

end ConstSmulGeneric

section ConstSmulReal

variable [InnerProductSpace ℝ F] {f : F → ℝ} (c : ℝ)

-- OPTLIB-0545

theorem HasGradientAtFilter.const_smul' (h : HasGradientAtFilter f f' x L) :
    HasGradientAtFilter (fun x => c • f x) (c • f') x L := by
  exact _root_.HasGradientAtFilter.const_smul h c

-- OPTLIB-0546

theorem HasGradientWithinAt.const_smul' (h : HasGradientWithinAt f f' s x) :
    HasGradientWithinAt (fun x => c • f x) (c • f') s x := by
  exact _root_.HasGradientWithinAt.const_smul h c

-- OPTLIB-0547

theorem HasGradientAt.const_smul' (h : HasGradientAt f f' x) :
    HasGradientAt (fun x => c • f x) (c • f') x := by
  exact _root_.HasGradientAt.const_smul h c

-- OPTLIB-0548

theorem gradient_const_smul' (h : DifferentiableAt ℝ f x) (c : ℝ) :
    ∇ (fun y => c • f y) x = c • ∇ f x := by
  exact _root_.gradient_const_smul h c

end ConstSmulReal

section MulConstGeneric

variable {c' a' : F} {c a : F → 𝕜} {x : F} (d b : 𝕜)

-- OPTLIB-0589

theorem HasGradientWithinAt.mul_const (hc : HasGradientWithinAt c c' s x) :
    HasGradientWithinAt (fun y => c y * d) ((starRingEnd 𝕜) d • c') s x := by
  exact _root_.HasGradientWithinAt.mul_const hc d

-- OPTLIB-0590

theorem HasGradientAt.mul_const (hc : HasGradientAt c c' x) :
    HasGradientAt (fun y => c y * d) ((starRingEnd 𝕜) d • c') x := by
  exact _root_.HasGradientAt.mul_const hc d

-- OPTLIB-0591

theorem gradient_mul_const (hc : DifferentiableAt 𝕜 c x) :
    ∇ (fun y => c y * d) x = (starRingEnd 𝕜) d • ∇ c x := by
  exact _root_.gradient_mul_const hc d

-- OPTLIB-0593

theorem HasGradientWithinAt.const_mul (ha : HasGradientWithinAt a a' s x) :
    HasGradientWithinAt (fun y => b * a y) ((starRingEnd 𝕜) b • a') s x := by
  exact _root_.HasGradientWithinAt.const_mul ha b

-- OPTLIB-0594

theorem HasGradientAt.const_mul (ha : HasGradientAt a a' x) :
    HasGradientAt (fun y => b * a y) ((starRingEnd 𝕜) b • a') x := by
  exact _root_.HasGradientAt.const_mul ha b

-- OPTLIB-0595

theorem gradient_const_mul (ha : DifferentiableAt 𝕜 a x) :
    ∇ (fun y => b * a y) x = (starRingEnd 𝕜) b • ∇ a x := by
  exact _root_.gradient_const_mul ha b

end MulConstGeneric

section MulConstReal

variable [InnerProductSpace ℝ F] {c' a' : F} {c a : F → ℝ} {x : F} (d b : ℝ)

-- OPTLIB-0596

theorem HasGradientWithinAt.mul_const' (hc : HasGradientWithinAt c c' s x) :
    HasGradientWithinAt (fun y => c y * d) (d • c') s x := by
  exact _root_.HasGradientWithinAt.mul_const hc d

-- OPTLIB-0597

theorem HasGradientAt.mul_const' (hc : HasGradientAt c c' x) :
    HasGradientAt (fun y => c y * d) (d • c') x := by
  exact _root_.HasGradientAt.mul_const hc d

-- OPTLIB-0598

theorem gradient_mul_const' (hc : DifferentiableAt ℝ c x) :
    ∇ (fun y => c y * d) x = d • ∇ c x := by
  exact _root_.gradient_mul_const hc d

-- OPTLIB-0599

theorem HasGradientWithinAt.const_mul' (ha : HasGradientWithinAt a a' s x) :
    HasGradientWithinAt (fun y => b * a y) (b • a') s x := by
  exact _root_.HasGradientWithinAt.const_mul ha b

-- OPTLIB-0600

theorem HasGradientAt.const_mul' (ha : HasGradientAt a a' x) :
    HasGradientAt (fun y => b * a y) (b • a') x := by
  exact _root_.HasGradientAt.const_mul ha b

-- OPTLIB-0601

theorem gradient_const_mul' (ha : DifferentiableAt ℝ a x) :
    ∇ (fun y => b * a y) x = b • ∇ a x := by
  exact _root_.gradient_const_mul ha b

end MulConstReal

end OptlibRecovery.CalculationSMul

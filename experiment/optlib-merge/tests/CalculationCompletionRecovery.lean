/- Recovery of all fifteen remaining Calculation statements at the pinned target version.
Source: optsuite/optlib@5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3.
Source headers and section variables are retained; independent cross-version review is separate.
-/
import ReasLib.Analysis.Calculus.Gradient.Mul
import ReasLib.Analysis.Calculus.Gradient.Comp
import ReasLib.Analysis.Calculus.Gradient
noncomputable section
open Topology InnerProductSpace Set
namespace OptlibRecovery.CalculationCompletion
variable {𝕜 F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
variable {f : F → 𝕜} {f' x : F} {L : Filter F} {s : Set F}
local notation "∇" => gradient

section Composition
open Set Filter
variable {g : 𝕜 → 𝕜} {g' : 𝕜}
variable {L' : Filter 𝕜} {t : Set 𝕜}

-- OPTLIB-0535
theorem HasGradientAtFilter.comp
    (hg : HasGradientAtFilter g g' (f x) L') (hf : HasGradientAtFilter f f' x L)
    (hL : Tendsto f L L') : HasGradientAtFilter (g ∘ f) (g' • f') x L := by
  exact _root_.HasGradientAtFilter.comp hg hf hL

-- OPTLIB-0536
theorem HasGradientWithinAt.comp
    (hg : HasGradientWithinAt g g' t (f x)) (hf : HasGradientWithinAt f f' s x)
    (hst : MapsTo f s t) : HasGradientWithinAt (g ∘ f) (g' • f') s x := by
  exact _root_.HasGradientWithinAt.comp hg hf hst

-- OPTLIB-0537
theorem HasGradientAt.comp_hasGradientWithinAt
    (hg : HasGradientAt g g' (f x)) (hf : HasGradientWithinAt f f' s x) :
    HasGradientWithinAt (g ∘ f) (g' • f') s x := by
  exact _root_.HasGradientAt.comp_hasGradientWithinAt hg hf

-- OPTLIB-0538
theorem HasGradientWithinAt.comp_of_mem
    (hg : HasGradientWithinAt g g' t (f x)) (hf : HasGradientWithinAt f f' s x)
    (hst : Tendsto f (𝓝[s] x) (𝓝[t] f x)) : HasGradientWithinAt (g ∘ f) (g' • f') s x := by
  exact _root_.HasGradientAtFilter.comp hg hf hst

-- OPTLIB-0539
theorem HasGradientAt.comp (hg : HasGradientAt g g' (f x))
    (hf : HasGradientAt f f' x) : HasGradientAt (g ∘ f) (g' • f') x := by
  exact _root_.HasGradientAt.comp hg hf

-- OPTLIB-0540
theorem gradient.comp (hg : DifferentiableAt 𝕜 g (f x)) (hf : DifferentiableAt 𝕜 f x) :
    ∇ (g ∘ f) x = (∇ g (f x)) • (∇ f x) := by
  exact _root_.gradient_comp hg hf

end Composition
section Mul
variable {a' b' c' d' : F} {a b c d : F → 𝕜} {x : F}
open ContinuousLinearMap

-- OPTLIB-0581
lemma equiv_lemma_mul : c x • (toDual 𝕜 F) d' + d x • (toDual 𝕜 F) c'
    = (toDual 𝕜 F) ((starRingEnd 𝕜) (c x) • d' + (starRingEnd 𝕜) (d x) • c') := by
  rw [map_add]
  congr 1
  · exact SemilinearMapClass.map_smul_inv (σ' := starRingEnd 𝕜) (toDual 𝕜 F) (c x) d'
  · exact SemilinearMapClass.map_smul_inv (σ' := starRingEnd 𝕜) (toDual 𝕜 F) (d x) c'

-- OPTLIB-0582
theorem HasGradientAt.mul (hc : HasGradientAt c c' x) (hd : HasGradientAt d d' x) :
    HasGradientAt (fun y => c y * d y)
    ((starRingEnd 𝕜) (c x) • d' + (starRingEnd 𝕜) (d x) • c') x := by
  exact _root_.HasGradientAt.mul hc hd

-- OPTLIB-0583
theorem HasGradientWithinAt.mul (hc : HasGradientWithinAt c c' s x)
    (hd : HasGradientWithinAt d d' s x) :
    HasGradientWithinAt (fun y => c y * d y) ((starRingEnd 𝕜) (c x) • d'
      + (starRingEnd 𝕜) (d x) • c') s x := by
  exact _root_.HasGradientWithinAt.mul hc hd

-- OPTLIB-0584
theorem gradient_mul (hc : DifferentiableAt 𝕜 c x) (hd : DifferentiableAt 𝕜 d x) :
    ∇ (fun y => c y * d y) x = (starRingEnd 𝕜) (c x) • ∇ d x
      + (starRingEnd 𝕜) (d x) • ∇ c x := by
  exact _root_.gradient_fun_mul hc hd

variable [InnerProductSpace ℝ F] {a' b' c' d' : F} {a b c d : F → ℝ} {x : F}

-- OPTLIB-0585
theorem HasGradientAt.mul' (hc : HasGradientAt c c' x) (hd : HasGradientAt d d' x) :
    HasGradientAt (fun y => c y * d y) ((c x) • d' + (d x) • c') x := by
  exact _root_.HasGradientAt.mul hc hd

-- OPTLIB-0586
theorem HasGradientWithinAt.mul' (hc : HasGradientWithinAt c c' s x)
    (hd : HasGradientWithinAt d d' s x) :
    HasGradientWithinAt (fun y => c y * d y) ((c x) • d' + (d x) • c') s x := by
  exact _root_.HasGradientWithinAt.mul hc hd

-- OPTLIB-0587
theorem gradient_mul' (hc : DifferentiableAt ℝ c x) (hd : DifferentiableAt ℝ d x) :
    ∇ (fun y => c y * d y) x = (c x) • ∇ d x + (d x) • ∇ c x := by
  exact (_root_.gradient_mul hc hd).trans (add_comm _ _)

end Mul
section Mul_const
variable {c' a' : F} {c a : F → 𝕜} {x : F} (d b : 𝕜)

-- OPTLIB-0588
lemma equiv_lemma_mul_const : d • (toDual 𝕜 F) c' = (toDual 𝕜 F) ((starRingEnd 𝕜) d • c') := by
  exact SemilinearMapClass.map_smul_inv (σ' := starRingEnd 𝕜) (toDual 𝕜 F) _ _

-- OPTLIB-0592
lemma equiv_lemma_const_mul : b • (toDual 𝕜 F) a' = (toDual 𝕜 F) ((starRingEnd 𝕜) b • a') := by
  exact SemilinearMapClass.map_smul_inv (σ' := starRingEnd 𝕜) (toDual 𝕜 F) _ _

end Mul_const
end OptlibRecovery.CalculationCompletion

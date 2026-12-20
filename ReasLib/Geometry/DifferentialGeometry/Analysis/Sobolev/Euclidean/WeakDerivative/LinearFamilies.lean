/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Closedness

/-!
# Weak partial derivatives of a linear family

Linearity of weak derivatives holds almost everywhere. Passing to Lᵖ gives a
linear map, and a single estimate on the sum of component norms gives
continuous linear maps for every coordinate. Closedness of weak
differentiation identifies the derivatives after continuous extension.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
  (f : X →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
  (hw : ∀ x, DeGiorgi.MemW1p p (f x) Ω)

private def weakPartialLp (i : Fin d) (x : X) : Lp ℝ p (volume.restrict Ω) :=
  (chosenWeakPartialOrZero_memLp_of_mem (hw x) i).toLp _

omit [Fact (1 ≤ p)] in
private theorem weakPartialLp_coeFn (i : Fin d) (x : X) :
    weakPartialLp f hw i x =ᵐ[volume.restrict Ω] chosenWeakPartialOrZero p i (f x) Ω :=
  MemLp.coeFn_toLp _

private def weakPartialLinearMap (i : Fin d) : X →ₗ[ℝ] Lp ℝ p (volume.restrict Ω) where
  toFun := weakPartialLp f hw i
  map_add' x y := by
    apply Lp.ext
    refine (weakPartialLp_coeFn f hw i _).trans ?_
    rw [map_add]
    exact (chosenWeakPartialOrZero_add_ae Fact.out hΩ (hw x) (hw y) i).trans
      (((weakPartialLp_coeFn f hw i x).add (weakPartialLp_coeFn f hw i y)).symm.trans
        (Lp.coeFn_add _ _).symm)
  map_smul' c x := by
    apply Lp.ext
    refine (weakPartialLp_coeFn f hw i _).trans ?_
    rw [map_smul]
    exact (chosenWeakPartialOrZero_const_smul_ae Fact.out hΩ (hw x) c i).trans
      (((weakPartialLp_coeFn f hw i x).const_smul c).symm.trans (Lp.coeFn_smul c _).symm)

variable (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∑ j, eLpNorm
    (chosenWeakPartialOrZero p j (f x) Ω) p (volume.restrict Ω) ≤ ENNReal.ofReal C * ‖x‖ₑ)

include hb in
private theorem weakPartialLinearMap_norm_le (i : Fin d) (x : X) :
    ‖weakPartialLinearMap hΩ f hw i x‖ ≤ hb.choose * ‖x‖ := by
  let N (j : Fin d) := eLpNorm (chosenWeakPartialOrZero p j (f x) Ω) p (volume.restrict Ω)
  have h := (Finset.single_le_sum (f := N) (fun _ _ => zero_le)
    (Finset.mem_univ i)).trans (hb.choose_spec.2 x)
  change ‖(chosenWeakPartialOrZero_memLp_of_mem (hw x) i).toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  simpa only [N, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb.choose_spec.1,
    toReal_enorm] using ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      enorm_ne_top) h

/-- The bounded weak derivative in one coordinate of a linear family. -/
def weakPartialLpCLM (i : Fin d) : X →L[ℝ] Lp ℝ p (volume.restrict Ω) :=
  (weakPartialLinearMap hΩ f hw i).mkContinuous hb.choose
    (weakPartialLinearMap_norm_le hΩ f hw hb i)

theorem weakPartialLpCLM_coeFn (i : Fin d) (x : X) :
    weakPartialLpCLM hΩ f hw hb i x =ᵐ[volume.restrict Ω]
      chosenWeakPartialOrZero p i (f x) Ω :=
  weakPartialLp_coeFn f hw i x

/-- Extend a weak derivative identity from a dense family to all inputs. -/
theorem hasWeakPartialDeriv_of_denseRange {Y : Type*} [TopologicalSpace Y]
    {Z : Type*} {e : Z → Y} (he : DenseRange e)
    (i : Fin d) {u g : Y → Lp ℝ p (volume.restrict Ω)}
    (hu : Continuous u) (hg : Continuous g)
    (h : ∀ z, DeGiorgi.HasWeakPartialDeriv i (g (e z)) (u (e z)) Ω) (y : Y) :
    DeGiorgi.HasWeakPartialDeriv i (g y) (u y) Ω :=
  he.induction_on y ((isClosed_setOf_hasWeakPartialDeriv (Ω := Ω) (p := p) i).preimage (hu.prodMk hg)) h

end DifferentialGeometry.Analysis.Sobolev.Euclidean

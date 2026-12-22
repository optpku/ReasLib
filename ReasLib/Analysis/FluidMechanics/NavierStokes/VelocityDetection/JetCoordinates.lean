/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/PeriodicJets.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/TailJets.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/TailSpaceContDiffPartialDInfty.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/PeriodicSpaceRestrictRestrict.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.SpatialCalculus
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.JointCalculus

/-!
# Coordinate derivatives of a finite jet

The index, repeated coordinate derivative and smoothness arguments are common
to the periodic and vanishing-at-infinity spaces. Only evaluation of an entry
depends on the function space.
-/

noncomputable section
namespace OAI.VelocityDetection

open Set Function SpatialCalculus
open scoped Topology ContDiff

/-- Choose the order of a derivative and a word in the coordinate directions. -/
abbrev jetIndex (n a : ℕ) := Σ k : Fin (a + 1), Fin k.val → Fin n

/-- Differentiate along the coordinates in a word, starting at the final letter. -/
def wordPartial {n : ℕ} : {k : ℕ} → (Fin k → Fin n) → (Coord n → ℝ) → Coord n → ℝ
  | 0, _, f => f
  | _ + 1, w, f => SpatialCalculus.partialD (w 0) (wordPartial (Fin.tail w) f)

@[simp] theorem wordPartial_nil {n : ℕ} (w : Fin 0 → Fin n) (f : Coord n → ℝ) :
    wordPartial w f = f := rfl

@[simp] theorem wordPartial_cons {n k : ℕ} (i : Fin n) (w : Fin k → Fin n)
    (f : Coord n → ℝ) : wordPartial (Fin.cons i w) f =
      SpatialCalculus.partialD i (wordPartial w f) := by simp [wordPartial]

theorem contDiff_partialD_infty {n : ℕ} {f : Coord n → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin n) : ContDiff ℝ ∞ (partialD i f) := by
  have he : partialD i f = JointCalculus.dAlong (Pi.single i 1) f :=
    funext (partialD_eq_fderiv i (hf.differentiable (by simp)))
  rw [he]
  exact JointCalculus.contDiff_dAlong _ hf

theorem contDiff_wordPartial {n k : ℕ} {f : Coord n → ℝ}
    (hf : ContDiff ℝ ∞ f) (w : Fin k → Fin n) : ContDiff ℝ ∞ (wordPartial w f) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact contDiff_partialD_infty (ih (Fin.tail w)) (w 0)

theorem compactSupport_wordPartial {n k : ℕ} {f : Coord n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (w : Fin k → Fin n) :
    HasCompactSupport (wordPartial w f) := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    exact compactSupport_partialD (w 0)
      ((contDiff_wordPartial hf (Fin.tail w)).differentiable (by simp)) (ih (Fin.tail w))

theorem contDiff_uncurry_spatialD {n : ℕ} {f : ScalarField n}
    (hf : ContDiff ℝ ∞ (uncurry f)) (i : Fin n) :
    ContDiff ℝ ∞ (uncurry (spatialD i f)) := by
  have he : uncurry (spatialD i f) = JointCalculus.dAlong (0, Pi.single i 1) (uncurry f) :=
    funext (fun p => JointCalculus.spatialD_eq hf i p.1 p.2)
  rw [he]
  exact JointCalculus.contDiff_dAlong _ hf

theorem contDiff_uncurry_wordPartial {n k : ℕ} {f : ScalarField n}
    (hf : ContDiff ℝ ∞ (uncurry f)) (w : Fin k → Fin n) :
    ContDiff ℝ ∞ (fun p : ℝ × Coord n => wordPartial w (f p.1) p.2) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    exact contDiff_uncurry_spatialD (f := fun t => wordPartial (Fin.tail w) (f t))
      (ih (Fin.tail w)) (w 0)

end OAI.VelocityDetection

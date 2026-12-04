/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Asymptotics.UniformRemainder
public import ReasLib.Analysis.Calculus.FiniteTaylorJet.UniformRemainder
public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedMap
import all ReasLib.Analysis.Asymptotics.UniformRemainder
import all ReasLib.Analysis.Calculus.FiniteTaylorJet.UniformRemainder
import all ReasLib.Optimization.DFP.TwoPhaseControls.MixedMap

public section

noncomputable section

open Filter
open scoped Topology

namespace DFP.TwoLeg.Mixed

/-!
# Independent-radius mixed jets

This file records the proof interface needed before the paper-facing mixed expansion
theorems can be instantiated. It deliberately does not assert regularity of the raw
mixed evaluator: that analytic input belongs to a later cancellation proof.
-/

/-- The canonical mixed input state at radius `r`, with `r` independent of the signed
control coordinate of `θ`. -/
def independentRadiusPath (θ : ℝ × ℝ × ℝ) (r : ℝ) : ℝ × ℝ × ℝ :=
  input θ r

/-- The exact mixed output on the independent-radius path, evaluated using the signed
control coordinate of `θ`. -/
def independentRadiusOutput (θ : ℝ × ℝ × ℝ) (r : ℝ) : ℝ × ℝ × ℝ :=
  map θ.1 (independentRadiusPath θ r)

/-- The radius coordinate of the exact mixed output on the independent-radius path. -/
def independentRadiusRadius (θ : ℝ × ℝ × ℝ) (r : ℝ) : ℝ :=
  (independentRadiusOutput θ r).1

/-- The recovered shape coordinate of the exact mixed output on the independent-radius path. -/
def independentRadiusShape (θ : ℝ × ℝ × ℝ) (r : ℝ) : ℝ :=
  (independentRadiusOutput θ r).2.1

/-- The recovered high-scale coordinate of the exact mixed output on the independent-radius path. -/
def independentRadiusScale (θ : ℝ × ℝ × ℝ) (r : ℝ) : ℝ :=
  (independentRadiusOutput θ r).2.2

/-- The product of the closed interval `[-β, β]` and the closed ball of radius `B`
centered at zero in the shape and scale coordinates is compact for all real `β` and `B`. -/
theorem parameterSet_isCompact (β B : ℝ) :
    IsCompact (parameterSet β B) := by
  have hset : parameterSet β B = Set.Icc (-β) β ×ˢ Metric.closedBall
      (0 : ℝ × ℝ) B := by
    ext θ
    exact mem_parameterSet θ β B
  rw [hset]
  exact isCompact_Icc.prod (isCompact_closedBall (0 : ℝ × ℝ) B)

/-- A scalar coefficient germ records joint `C^m` regularity of `f` at `(θ, 0)` for
each `θ ∈ K` and identifies the factorial-normalized Taylor coefficients of `f θ`
at zero through degree `m` with `coeff`. -/
structure IndependentRadiusCoefficientGerm
    (f : (ℝ × ℝ × ℝ) → ℝ → ℝ) (K : Set (ℝ × ℝ × ℝ)) (m : ℕ)
    (coeff : Fin (m + 1) → (ℝ × ℝ × ℝ) → ℝ) : Prop where
  regularity : ∀ θ, θ ∈ K →
    ContDiffAt ℝ m (Function.uncurry f) (θ, 0)
  coefficient_eq : ∀ (n : Fin (m + 1)) (θ : ℝ × ℝ × ℝ), θ ∈ K →
    (FiniteTaylorJet.ofFunction ℝ m (f θ) 0).scalarCoeff n = coeff n θ

/-- Construct a coefficient germ from joint regularity and the prescribed Taylor coefficients. -/
def independentRadiusCoefficientGerm
    {f : (ℝ × ℝ × ℝ) → ℝ → ℝ} {K : Set (ℝ × ℝ × ℝ)} {m : ℕ}
    {coeff : Fin (m + 1) → (ℝ × ℝ × ℝ) → ℝ}
    (regularity : ∀ θ, θ ∈ K →
      ContDiffAt ℝ m (Function.uncurry f) (θ, 0))
    (coefficient_eq : ∀ (n : Fin (m + 1)) (θ : ℝ × ℝ × ℝ), θ ∈ K →
      (FiniteTaylorJet.ofFunction ℝ m (f θ) 0).scalarCoeff n = coeff n θ) :
    IndependentRadiusCoefficientGerm f K m coeff :=
  { regularity := regularity
    coefficient_eq := coefficient_eq }

/-- For a parameter in `K`, subtracting the polynomial prescribed by a scalar
coefficient germ gives the canonical finite Taylor remainder at every radius. -/
lemma scalarCoefficientGerm_residual_eq
    {f : (ℝ × ℝ × ℝ) → ℝ → ℝ} {K : Set (ℝ × ℝ × ℝ)} {m : ℕ}
    {coeff : Fin (m + 1) → (ℝ × ℝ × ℝ) → ℝ}
    (hGerm : IndependentRadiusCoefficientGerm f K m coeff)
    {θ : ℝ × ℝ × ℝ} (hθ : θ ∈ K) (r : ℝ) :
    f θ r - ∑ n : Fin (m + 1), coeff n θ * r ^ (n : ℕ) =
      (FiniteTaylorJet.ofFunction ℝ m (f θ) 0).remainder (f θ) 0 r := by
  rw [FiniteTaylorJet.remainder_def]
  rw [FiniteTaylorJet.eval_eq_sum_smul_scalarCoeff]
  simp only [zero_add, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [hGerm.coefficient_eq n θ hθ]
  ring

/-- On a compact parameter set `K`, a scalar coefficient germ gives a uniform
order-`m` bound on the prescribed polynomial residual for every positive constant `C`. -/
theorem uniformRemainderOn_of_independentRadiusGerm
    {f : (ℝ × ℝ × ℝ) → ℝ → ℝ} {K : Set (ℝ × ℝ × ℝ)} {m : ℕ}
    {coeff : Fin (m + 1) → (ℝ × ℝ × ℝ) → ℝ}
    (hK : IsCompact K)
    (hGerm : IndependentRadiusCoefficientGerm f K m coeff)
    (C : ℝ) (hC : 0 < C) :
    Asymptotics.IsUniformRemainderOn
      (fun θ r ↦ f θ r - ∑ n : Fin (m + 1), coeff n θ * r ^ (n : ℕ))
      K C (m : ℝ) := by
  have hJet := FiniteTaylorJet.uniformRemainderOn_of_contDiffAt m f 0 K hK
    (fun θ hθ ↦ hGerm.regularity θ hθ) C hC
  obtain ⟨δ, hδ, hbound⟩ := FiniteTaylorJet.IsUniformRemainderOn.bound hJet
  unfold Asymptotics.IsUniformRemainderOn
  refine ⟨δ, hδ, ?_⟩
  intro θ hθ r hr
  have hrnorm : ‖r‖ < δ := by
    simpa only [Real.norm_eq_abs] using hr
  have hbound' := hbound θ hθ r hrnorm
  dsimp only
  rw [scalarCoefficientGerm_residual_eq hGerm hθ r]
  simpa only [Real.norm_eq_abs] using hbound'

/-- The coefficients of the mixed radius polynomial through degree three, with zero
constant and cubic coefficients and linear coefficient one. -/
def radiusCoefficient (n : Fin 4) (θ : ℝ × ℝ × ℝ) : ℝ :=
  (![0, 1, θ.1 * (6 * θ.2.2 + 5 * θ.2.1 - 300) / 18, 0] : Fin 4 → ℝ) n

/-- The coefficients of the mixed shape polynomial through degree two, with
constant coefficient two and zero quadratic coefficient. -/
def shapeCoefficient (n : Fin 3) (θ : ℝ × ℝ × ℝ) : ℝ :=
  (![2, θ.1 * (6 * θ.2.2 - θ.2.1 + 348) / 9, 0] : Fin 3 → ℝ) n

/-- The coefficients of the mixed high-scale polynomial through degree two, with
constant coefficient one, linear coefficient `8 * θ.1`, and zero quadratic coefficient. -/
def scaleCoefficient (n : Fin 3) (θ : ℝ × ℝ × ℝ) : ℝ :=
  (![1, 8 * θ.1, 0] : Fin 3 → ℝ) n

/-- The mixed radius coefficient polynomial evaluates to the sum of its linear and
quadratic terms. -/
lemma radiusCoefficient_polynomial (θ : ℝ × ℝ × ℝ) (r : ℝ) :
    ∑ n : Fin 4, radiusCoefficient n θ * r ^ (n : ℕ) =
      r + (θ.1 * (6 * θ.2.2 + 5 * θ.2.1 - 300) / 18) * r ^ 2 := by
  simp [radiusCoefficient, Fin.sum_univ_succ]

/-- The mixed shape coefficient polynomial evaluates to its constant and linear terms. -/
lemma shapeCoefficient_polynomial (θ : ℝ × ℝ × ℝ) (r : ℝ) :
    ∑ n : Fin 3, shapeCoefficient n θ * r ^ (n : ℕ) =
      2 + (θ.1 * (6 * θ.2.2 - θ.2.1 + 348) / 9) * r := by
  simp [shapeCoefficient, Fin.sum_univ_succ]

/-- The mixed high-scale coefficient polynomial evaluates to its constant and linear terms. -/
lemma scaleCoefficient_polynomial (θ : ℝ × ℝ × ℝ) (r : ℝ) :
    ∑ n : Fin 3, scaleCoefficient n θ * r ^ (n : ℕ) =
      1 + 8 * θ.1 * r := by
  simp [scaleCoefficient, Fin.sum_univ_succ]

/-- On a compact parameter set `K`, a radius coefficient germ gives a uniform
order-three bound on the residual after subtracting the mixed radius polynomial,
for every positive constant `C`. -/
theorem radiusRemainderOn_of_germ
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K)
    (hGerm : IndependentRadiusCoefficientGerm independentRadiusRadius K 3
      radiusCoefficient) (C : ℝ) (hC : 0 < C) :
    Asymptotics.IsUniformRemainderOn
      (fun θ r ↦ independentRadiusRadius θ r - r -
        (θ.1 * (6 * θ.2.2 + 5 * θ.2.1 - 300) / 18) * r ^ 2)
      K C 3 := by
  have hraw := uniformRemainderOn_of_independentRadiusGerm hK hGerm C hC
  unfold Asymptotics.IsUniformRemainderOn at hraw
  obtain ⟨δ, hδ, hbound⟩ := hraw
  unfold Asymptotics.IsUniformRemainderOn
  refine ⟨δ, hδ, ?_⟩
  intro θ hθ r hr
  have hbound' := hbound θ hθ r hr
  dsimp only at hbound' ⊢
  rw [radiusCoefficient_polynomial] at hbound'
  calc
    ‖independentRadiusRadius θ r - r -
        (θ.1 * (6 * θ.2.2 + 5 * θ.2.1 - 300) / 18) * r ^ 2‖ =
      ‖independentRadiusRadius θ r -
        (r + (θ.1 * (6 * θ.2.2 + 5 * θ.2.1 - 300) / 18) * r ^ 2)‖ := by
      congr 1
      ring
    _ ≤ C * |r| ^ (3 : ℝ) := hbound'

/-- On a compact parameter set `K`, a shape coefficient germ gives a uniform
order-two bound on the residual after subtracting the mixed shape polynomial,
for every positive constant `C`. -/
theorem shapeRemainderOn_of_germ
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K)
    (hGerm : IndependentRadiusCoefficientGerm independentRadiusShape K 2
      shapeCoefficient) (C : ℝ) (hC : 0 < C) :
    Asymptotics.IsUniformRemainderOn
      (fun θ r ↦ independentRadiusShape θ r - 2 -
        (θ.1 * (6 * θ.2.2 - θ.2.1 + 348) / 9) * r)
      K C 2 := by
  have hraw := uniformRemainderOn_of_independentRadiusGerm hK hGerm C hC
  unfold Asymptotics.IsUniformRemainderOn at hraw
  obtain ⟨δ, hδ, hbound⟩ := hraw
  unfold Asymptotics.IsUniformRemainderOn
  refine ⟨δ, hδ, ?_⟩
  intro θ hθ r hr
  have hbound' := hbound θ hθ r hr
  dsimp only at hbound' ⊢
  rw [shapeCoefficient_polynomial] at hbound'
  calc
    ‖independentRadiusShape θ r - 2 -
        (θ.1 * (6 * θ.2.2 - θ.2.1 + 348) / 9) * r‖ =
      ‖independentRadiusShape θ r -
        (2 + (θ.1 * (6 * θ.2.2 - θ.2.1 + 348) / 9) * r)‖ := by
      congr 1
      ring
    _ ≤ C * |r| ^ (2 : ℝ) := hbound'

/-- On a compact parameter set `K`, a high-scale coefficient germ gives a uniform
order-two bound on the residual after subtracting the mixed high-scale polynomial,
for every positive constant `C`. -/
theorem scaleRemainderOn_of_germ
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K)
    (hGerm : IndependentRadiusCoefficientGerm independentRadiusScale K 2
      scaleCoefficient) (C : ℝ) (hC : 0 < C) :
    Asymptotics.IsUniformRemainderOn
      (fun θ r ↦ independentRadiusScale θ r - 1 - 8 * θ.1 * r)
      K C 2 := by
  have hraw := uniformRemainderOn_of_independentRadiusGerm hK hGerm C hC
  unfold Asymptotics.IsUniformRemainderOn at hraw
  obtain ⟨δ, hδ, hbound⟩ := hraw
  unfold Asymptotics.IsUniformRemainderOn
  refine ⟨δ, hδ, ?_⟩
  intro θ hθ r hr
  have hbound' := hbound θ hθ r hr
  dsimp only at hbound' ⊢
  rw [scaleCoefficient_polynomial] at hbound'
  calc
    ‖independentRadiusScale θ r - 1 - 8 * θ.1 * r‖ =
      ‖independentRadiusScale θ r - (1 + 8 * θ.1 * r)‖ := by
      congr 1
      ring
    _ ≤ C * |r| ^ (2 : ℝ) := hbound'

/-- A mixed remainder certificate records the radius, shape, and high-scale coefficient
germs of orders three, two, and two, together with a positive constant for each residual. -/
structure IndependentRadiusMixedRemainderCertificate
    (K : Set (ℝ × ℝ × ℝ))
    (radiusConstant shapeConstant scaleConstant : ℝ) : Prop where
  radius_germ :
    IndependentRadiusCoefficientGerm independentRadiusRadius K 3 radiusCoefficient
  shape_germ :
    IndependentRadiusCoefficientGerm independentRadiusShape K 2 shapeCoefficient
  scale_germ :
    IndependentRadiusCoefficientGerm independentRadiusScale K 2 scaleCoefficient
  radiusConstant_pos : 0 < radiusConstant
  shapeConstant_pos : 0 < shapeConstant
  scaleConstant_pos : 0 < scaleConstant

/-- Construct a mixed remainder certificate from its three coefficient germs and positive constants. -/
def independentRadiusMixedRemainderCertificate
    {K : Set (ℝ × ℝ × ℝ)}
    {radiusConstant shapeConstant scaleConstant : ℝ}
    (radius_germ :
      IndependentRadiusCoefficientGerm independentRadiusRadius K 3 radiusCoefficient)
    (shape_germ :
      IndependentRadiusCoefficientGerm independentRadiusShape K 2 shapeCoefficient)
    (scale_germ :
      IndependentRadiusCoefficientGerm independentRadiusScale K 2 scaleCoefficient)
    (radiusConstant_pos : 0 < radiusConstant)
    (shapeConstant_pos : 0 < shapeConstant)
    (scaleConstant_pos : 0 < scaleConstant) :
    IndependentRadiusMixedRemainderCertificate
      K radiusConstant shapeConstant scaleConstant :=
  { radius_germ := radius_germ
    shape_germ := shape_germ
    scale_germ := scale_germ
    radiusConstant_pos := radiusConstant_pos
    shapeConstant_pos := shapeConstant_pos
    scaleConstant_pos := scaleConstant_pos }

/-- On a compact parameter set `K`, the three germs of a mixed remainder certificate
give uniform radius, shape, and high-scale residual bounds of orders three, two, and two
with the respective certified constants. -/
theorem IndependentRadiusMixedRemainderCertificate.uniformRemainders
    {K : Set (ℝ × ℝ × ℝ)}
    {radiusConstant shapeConstant scaleConstant : ℝ}
    (certificate : IndependentRadiusMixedRemainderCertificate
      K radiusConstant shapeConstant scaleConstant)
    (hK : IsCompact K) :
    Asymptotics.IsUniformRemainderOn
        (fun θ r ↦ independentRadiusRadius θ r - r -
          (θ.1 * (6 * θ.2.2 + 5 * θ.2.1 - 300) / 18) * r ^ 2)
        K radiusConstant 3 ∧
      Asymptotics.IsUniformRemainderOn
        (fun θ r ↦ independentRadiusShape θ r - 2 -
          (θ.1 * (6 * θ.2.2 - θ.2.1 + 348) / 9) * r)
        K shapeConstant 2 ∧
      Asymptotics.IsUniformRemainderOn
        (fun θ r ↦ independentRadiusScale θ r - 1 - 8 * θ.1 * r)
        K scaleConstant 2 := by
  have hradius := radiusRemainderOn_of_germ hK certificate.radius_germ
    radiusConstant certificate.radiusConstant_pos
  have hshape := shapeRemainderOn_of_germ hK certificate.shape_germ
    shapeConstant certificate.shapeConstant_pos
  have hscale := scaleRemainderOn_of_germ hK certificate.scale_germ
    scaleConstant certificate.scaleConstant_pos
  exact ⟨hradius, hshape, hscale⟩

end DFP.TwoLeg.Mixed

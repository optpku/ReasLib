/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.LocalCutoff.GraphJetTransform.FixedSectionDerivativeBridge
public import ReasLib.Analysis.Calculus.LocalCutoff.GraphJetTransform.TopSectionOperator

/-!
# Order-one holonomic sections from secant limits

For a real-parameter curve, a bounded-section secant certificate for the
zeroth Taylor coefficient supplies a scaled limit. The scalar-source
multilinear equivalences turn this limit into a continuous order-one section.
Its left curry is the Fréchet derivative of the zeroth coefficient, giving
the continuity and derivative relation required by order-one holonomic data.
-/

public section

noncomputable section

open scoped Topology

universe u

namespace LocalCutoff.GraphTransform.FixedSectionSecantCertificate

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Represent the scaled bounded limit of a secant certificate for the zeroth Taylor
coefficient as a one-variable continuous multilinear section. -/
noncomputable def orderOneSection
    {ζ : ℝ → X}
    (certificate :
      FixedSectionSecantCertificate
        (fun y : ℝ => (ftaylorSeries ℝ ζ y) 0))
    (u : ℝ) : (ℝ [×1]→L[ℝ] X) :=
  ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 1) X
    ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 0) X).symm
      (certificate.scale • certificate.limitSection u))

/-- At each point, the left curry of the order-one section is the continuous linear map
determined by the scaled secant limit. -/
theorem orderOneSection_curryLeft
    {ζ : ℝ → X}
    (certificate :
      FixedSectionSecantCertificate
        (fun y : ℝ => (ftaylorSeries ℝ ζ y) 0))
    (u : ℝ) :
    (orderOneSection certificate u).curryLeft =
      ContinuousLinearMap.toSpanSingleton ℝ
        (certificate.scale • certificate.limitSection u) := by
  apply ContinuousLinearMap.ext
  intro t
  apply ContinuousMultilinearMap.ext
  intro z
  have hz : z = (fun _ : Fin 0 => (1 : ℝ)) := Subsingleton.elim _ _
  rw [hz]
  have hinv :
      (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 0) X).symm
          (certificate.scale • certificate.limitSection u) =
        (certificate.scale • certificate.limitSection u) (fun _ ↦ 1) := by
    rfl
  dsimp only [orderOneSection]
  rw [hinv]
  simp [ContinuousMultilinearMap.piFieldEquiv,
    ContinuousMultilinearMap.curryLeft_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_smul, mul_comm]

/-- The order-one section is continuous by continuity of the bounded limit section and
the scalar-source multilinear equivalences. -/
theorem continuous_orderOneSection
    {ζ : ℝ → X}
    (certificate :
      FixedSectionSecantCertificate
        (fun y : ℝ => (ftaylorSeries ℝ ζ y) 0)) :
    Continuous (orderOneSection certificate) := by
  have hconst : Continuous (fun _ : ℝ => certificate.scale) := continuous_const
  have hscaled : Continuous (fun u : ℝ =>
      certificate.scale • certificate.limitSection u) :=
    hconst.smul certificate.limitSection.continuous
  have hzero : Continuous (fun u : ℝ =>
      (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 0) X).symm
        (certificate.scale • certificate.limitSection u)) :=
    (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 0) X).symm.continuous.comp hscaled
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 1) X).continuous.comp hzero

/-- At each point, the left curry of the order-one section is the Fréchet derivative
of the zeroth Taylor coefficient. -/
theorem orderOneSection_hasFDerivAt
    {ζ : ℝ → X}
    (certificate :
      FixedSectionSecantCertificate
        (fun y : ℝ => (ftaylorSeries ℝ ζ y) 0)) :
    ∀ u, HasFDerivAt (fun y ↦ (ftaylorSeries ℝ ζ y) 0)
      (orderOneSection certificate u).curryLeft u := by
  intro u
  have hderiv := (certificate.hasDerivAt u).hasFDerivAt
  rw [orderOneSection_curryLeft certificate u]
  exact hderiv

/-- A bounded-section secant certificate for the zeroth Taylor coefficient gives
order-one holonomic data with the represented section and its continuity and derivative laws. -/
noncomputable def toOrderOneHolonomicSectionData
    {ζ : ℝ → X}
    (certificate :
      FixedSectionSecantCertificate
        (fun y : ℝ => (ftaylorSeries ℝ ζ y) 0)) :
    LocalInvariantGraph.OrderOneHolonomicSectionData ζ :=
  { value := orderOneSection certificate
    continuous_value := continuous_orderOneSection certificate
    derivative := orderOneSection_hasFDerivAt certificate }

end LocalCutoff.GraphTransform.FixedSectionSecantCertificate

/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.PartialDerivative.Coordinates
import ReasLib.Analysis.Calculus.ContDiff.Matrix
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.Christoffel
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Riemann.Defs

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section


open Set Function Bundle
open scoped Topology Manifold BigOperators ContDiff Matrix

namespace DifferentialGeometry.Geometry.Curvature


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

section Local

open DifferentialGeometry.Tensor.Coordinates

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smooth metric coefficients at a single parameter and chart point. Only
the spatial domain has to be open. This covers a family at a time endpoint
and ordinary joint smoothness by taking the parameter set to be universal. -/
structure ChartGramSmoothWithinAt (g : P → SmoothRiemannianMetric I M) (α : M)
    (S : Set P) (p : P × E) : Prop where
  mem : p ∈ S ×ˢ interior (extChartAt I α).target
  entry : ∀ i j, ContDiffWithinAt ℝ ∞ (fun q : P × E => chartGramOnE (I := I) (g q.1) α i j q.2)
    (S ×ˢ interior (extChartAt I α).target) p

namespace ChartGramSmoothWithinAt

variable {g : P → SmoothRiemannianMetric I M} {α : M} {S : Set P} {p : P × E}

lemma of_contDiffOn
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun q : P × E => chartGramOnE (I := I) (g q.1) α i j q.2)
      (S ×ˢ interior (extChartAt I α).target))
    (hp : p ∈ S ×ˢ interior (extChartAt I α).target) :
    ChartGramSmoothWithinAt (I := I) g α S p :=
  ⟨hp, fun i j => h i j p hp⟩

lemma of_contDiffAt
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun q : P × E => chartGramOnE (I := I) (g q.1) α i j q.2) p)
    (hy : p.2 ∈ interior (extChartAt I α).target) :
    ChartGramSmoothWithinAt (I := I) g α univ p :=
  ⟨⟨mem_univ _, hy⟩, fun i j => (h i j).contDiffWithinAt⟩

variable (h : ChartGramSmoothWithinAt (I := I) g α S p)
include h

lemma inv (k l : Fin (Module.finrank ℝ E)) :
    ContDiffWithinAt ℝ ∞ (fun q : P × E => chartInvGramOnE (I := I) (g q.1) α k l q.2)
      (S ×ˢ interior (extChartAt I α).target) p :=
  Matrix.contDiffWithinAt_inv_entry (A := fun q : P × E =>
    chartGramMatrix (I := I) (g q.1) α ((extChartAt I α).symm q.2)) h.entry
      (chartGramMatrix_det_pos (I := I) (g p.1) α
        (extChartAt_symm_mem_trivializationAt_baseSet α (interior_subset h.mem.2))).ne' k l

lemma spatialPartial {f : P × E → ℝ}
    (hf : ContDiffWithinAt ℝ ∞ f (S ×ˢ interior (extChartAt I α).target) p)
    (i : Fin (Module.finrank ℝ E)) :
    ContDiffWithinAt ℝ ∞ (fun q => partialDeriv i (fun y => f (q.1, y)) q.2)
      (S ×ˢ interior (extChartAt I α).target) p :=
  partialDeriv.contDiffWithinAt_prod hf h.mem isOpen_interior (by simp) i

lemma bracket (i j l : Fin (Module.finrank ℝ E)) :
    ContDiffWithinAt ℝ ∞ (fun q : P × E => chartChristoffelBracket (I := I) (g q.1) α i j l q.2)
      (S ×ˢ interior (extChartAt I α).target) p :=
  ((h.spatialPartial (h.entry l j) i).add (h.spatialPartial (h.entry l i) j)).sub (h.spatialPartial (h.entry i j) l)

lemma christoffel (i j k : Fin (Module.finrank ℝ E)) :
    ContDiffWithinAt ℝ ∞ (fun q : P × E => chartChristoffel (I := I) (g q.1) α i j k q.2)
      (S ×ˢ interior (extChartAt I α).target) p := by
  simp_rw [chartChristoffel_eq_sum_invGramOnE_chartChristoffelBracket]
  exact contDiffWithinAt_const.mul (ContDiffWithinAt.sum fun l _ => (h.inv k l).mul (h.bracket i j l))

lemma riemann (i j k l : Fin (Module.finrank ℝ E)) :
    ContDiffWithinAt ℝ ∞ (fun q : P × E => chartRiemannTensor (I := I) (g q.1) α i j k l q.2)
      (S ×ˢ interior (extChartAt I α).target) p := by
  simp_rw [chartRiemannTensor_def]
  refine ((h.spatialPartial (h.christoffel i k l) j).sub (h.spatialPartial (h.christoffel i j l) k)).add ?_
  exact ContDiffWithinAt.sum fun m _ =>
    ((h.christoffel j m l).mul (h.christoffel i k m)).sub
      ((h.christoffel k m l).mul (h.christoffel i j m))

lemma ricci (i k : Fin (Module.finrank ℝ E)) :
    ContDiffWithinAt ℝ ∞ (fun q : P × E => chartRicciTensor (I := I) (g q.1) α i k q.2)
      (S ×ˢ interior (extChartAt I α).target) p := by
  simp_rw [chartRicciTensor_def]
  exact ContDiffWithinAt.sum fun j _ => h.riemann i j k j

end ChartGramSmoothWithinAt

end Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_joint_contDiffAt
    (Ψ : ℝ → E → ℝ) (q : Fin (Module.finrank ℝ E)) {s₀ : ℝ} {y₀ : E}
    (hΨ : ContDiffAt ℝ ∞ (fun r : ℝ × E => Ψ r.1 r.2) (s₀, y₀)) :
    ContDiffAt ℝ ∞
      (fun p : ℝ × E => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (fun y => Ψ p.1 y) p.2) (s₀, y₀) := by
  exact Tensor.Coordinates.partialDeriv.contDiffAt_prod hΨ (by simp) q

variable (gfam : ℝ → SmoothRiemannianMetric I M) (α : M)

def chartGramFamilyJointSmoothOn (S : Set ℝ) : Prop :=
  ∀ (i j : Fin (Module.finrank ℝ E)) {s₀ : ℝ} {y₀ : E}, s₀ ∈ S →
    y₀ ∈ interior (extChartAt I α).target →
    ContDiffAt ℝ ∞ (fun p : ℝ × E => chartGramOnE (I := I) (gfam p.1) α i j p.2) (s₀, y₀)

omit [NeZero (Module.finrank ℝ E)] in
lemma chartGramFamilyJointSmoothOn.atPoint
    {g : ℝ → SmoothRiemannianMetric I M} {a : M} {S : Set ℝ} {s : ℝ} {y : E}
    (hG : chartGramFamilyJointSmoothOn (I := I) g a S)
    (hs : s ∈ S) (hy : y ∈ interior (extChartAt I a).target) :
    ChartGramSmoothWithinAt (I := I) g a univ (s, y) :=
  ChartGramSmoothWithinAt.of_contDiffAt (fun i j => hG i j hs hy) hy

omit [NeZero (Module.finrank ℝ E)] in
lemma chartGramFamilyJointSmoothOn_const
    (g : SmoothRiemannianMetric I M) (α : M) (S : Set ℝ) :
    chartGramFamilyJointSmoothOn (I := I) (fun _ : ℝ => g) α S := by
  intro i j s₀ y₀ _ hy
  have hsnd : ContDiffAt ℝ ∞ (Prod.snd : ℝ × E → E) (s₀, y₀) := contDiffAt_snd
  exact (((chartGramOnE_contDiffOn (I := I) g α i j).mono interior_subset).contDiffAt
    (isOpen_interior.mem_nhds hy)).comp (s₀, y₀) hsnd

omit [NeZero (Module.finrank ℝ E)] in
lemma chartInvGramOnE_joint_contDiffAt {S : Set ℝ}
    (hG : chartGramFamilyJointSmoothOn (I := I) gfam α S)
    (k l : Fin (Module.finrank ℝ E)) {s₀ : ℝ} {y₀ : E} (hs : s₀ ∈ S)
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun p : ℝ × E => chartInvGramOnE (I := I) (gfam p.1) α k l p.2) (s₀, y₀) := by
  have h := hG.atPoint hs hy
  exact (h.inv k l).contDiffAt ((isOpen_univ.prod isOpen_interior).mem_nhds h.mem)

omit [NeZero (Module.finrank ℝ E)] in
lemma chartChristoffelBracket_joint_contDiffAt {S : Set ℝ}
    (hG : chartGramFamilyJointSmoothOn (I := I) gfam α S)
    (i j l : Fin (Module.finrank ℝ E)) {s₀ : ℝ} {y₀ : E} (hs : s₀ ∈ S)
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun r : ℝ × E => chartChristoffelBracket (I := I) (gfam r.1) α i j l r.2) (s₀, y₀) := by
  have h := hG.atPoint hs hy
  exact (h.bracket i j l).contDiffAt ((isOpen_univ.prod isOpen_interior).mem_nhds h.mem)

omit [NeZero (Module.finrank ℝ E)] in
lemma chartChristoffel_joint_contDiffAt {S : Set ℝ}
    (hG : chartGramFamilyJointSmoothOn (I := I) gfam α S)
    (i j k : Fin (Module.finrank ℝ E)) {s₀ : ℝ} {y₀ : E} (hs : s₀ ∈ S)
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun r : ℝ × E => chartChristoffel (I := I) (gfam r.1) α i j k r.2) (s₀, y₀) := by
  have h := hG.atPoint hs hy
  exact (h.christoffel i j k).contDiffAt ((isOpen_univ.prod isOpen_interior).mem_nhds h.mem)

omit [NeZero (Module.finrank ℝ E)] in
lemma partial_chartChristoffel_joint_contDiffAt {S : Set ℝ}
    (hG : chartGramFamilyJointSmoothOn (I := I) gfam α S)
    (m i j k : Fin (Module.finrank ℝ E)) {s₀ : ℝ} {y₀ : E} (hs : s₀ ∈ S)
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun r : ℝ × E =>
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (fun y => chartChristoffel (I := I) (gfam r.1) α i j k y) r.2)
      (s₀, y₀) := by
  have h := hG.atPoint hs hy
  exact (h.spatialPartial (h.christoffel i j k) m).contDiffAt ((isOpen_univ.prod isOpen_interior).mem_nhds h.mem)

omit [NeZero (Module.finrank ℝ E)] in
lemma chartRiemannTensor_joint_contDiffAt {S : Set ℝ} (hG : chartGramFamilyJointSmoothOn (I := I) gfam α S)
    (i j k l : Fin (Module.finrank ℝ E)) {s₀ : ℝ} {y₀ : E} (hs : s₀ ∈ S)
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun r : ℝ × E => chartRiemannTensor (I := I) (gfam r.1) α i j k l r.2) (s₀, y₀) := by
  have h := hG.atPoint hs hy
  exact (h.riemann i j k l).contDiffAt ((isOpen_univ.prod isOpen_interior).mem_nhds h.mem)

omit [NeZero (Module.finrank ℝ E)] in
lemma chartRicciTensor_joint_contDiffAt {S : Set ℝ} (hG : chartGramFamilyJointSmoothOn (I := I) gfam α S)
    (i k : Fin (Module.finrank ℝ E)) {s₀ : ℝ} {y₀ : E} (hs : s₀ ∈ S)
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun r : ℝ × E => chartRicciTensor (I := I) (gfam r.1) α i k r.2) (s₀, y₀) := by
  have h := hG.atPoint hs hy
  exact (h.ricci i k).contDiffAt ((isOpen_univ.prod isOpen_interior).mem_nhds h.mem)

end DifferentialGeometry.Geometry.Curvature

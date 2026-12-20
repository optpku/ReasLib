/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Suwan Wu, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith

/-!
# Separation and relative openness for affine spans

In a real vector space with the module topology, a point outside the affine
span of a nonempty set can be strictly separated from that set by a continuous
linear functional. The construction uses a functional constant on the affine
span. Translating a relatively open set by one of its points identifies it
with an open subset of the direction submodule of its affine span.

In finite-dimensional real normed spaces, a quotient map restricted to a
submodule is open onto its image. In particular, a quotient of real
coordinate space sends open subsets of an affine span's direction to open
subsets of the image direction.
-/

public section

/-- A point outside the affine span of a nonempty set `S` admits a continuous linear
functional taking strictly larger values there than on `S`. The construction chooses a
functional constant on the affine span. -/
lemma exists_strictSep_point_of_not_mem_affineSpan {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsModuleTopology ℝ E] {S : Set E} (hS : S.Nonempty) {x0 : E}
    (hx0 : x0 ∉ affineSpan ℝ S) : ∃ f : StrongDual ℝ E, ∀ x ∈ S, f x < f x0 := by
  classical
  obtain ⟨p, hpS⟩ := hS
  let A : AffineSubspace ℝ E := affineSpan ℝ S
  have hpA : p ∈ A := subset_affineSpan ℝ S hpS
  have hvnot : x0 -ᵥ p ∉ A.direction := by
    intro hv
    exact hx0 <| (AffineSubspace.vsub_right_mem_direction_iff_mem hpA x0).1 hv
  obtain ⟨l, hlv, hker⟩ := Submodule.exists_le_ker_of_notMem (p := A.direction) hvnot
  let f0 : StrongDual ℝ E :=
    { toLinearMap := l
      cont := IsModuleTopology.continuous_of_linearMap (R := ℝ) (A := E) (B := ℝ) l }
  have hdiffne : f0 (x0 - p) ≠ 0 := by
    simpa [f0, vsub_eq_sub] using hlv
  let f : StrongDual ℝ E := if f0 (x0 - p) < 0 then -f0 else f0
  refine ⟨f, ?_⟩
  intro x hxS
  have hxA : x ∈ A := subset_affineSpan ℝ S hxS
  have hxsub : x - p ∈ A.direction := by
    simpa [vsub_eq_sub] using (AffineSubspace.vsub_mem_direction hxA hpA)
  have hxker' : l (x - p) = 0 := by
    have : x - p ∈ LinearMap.ker l := hker hxsub
    simpa using this
  have hxEq : f0 x = f0 p := by
    have : l x - l p = 0 := by simpa [LinearMap.map_sub] using hxker'
    have : l x = l p := sub_eq_zero.mp this
    simpa [f0] using this
  have hx0decomp : f0 x0 = f0 (x0 - p) + f0 p := by
    rw [← f0.map_add, sub_add_cancel]
  by_cases hneg : f0 (x0 - p) < 0
  · -- If the difference is negative, negate to make it positive.
    have hx0lt : f0 x0 < f0 x := by
      have : f0 x0 < f0 p := by linarith [hx0decomp, hneg]
      simpa [hxEq] using this
    -- `(-f0) x < (-f0) x0` is equivalent to `f0 x0 < f0 x`.
    have : (-f0) x < (-f0) x0 := by simpa using (neg_lt_neg hx0lt)
    have hf : f = -f0 := by
      unfold f
      exact ite_eq_left hneg
    simpa [hf] using this
  · have hpos : 0 < f0 (x0 - p) :=
      lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm hdiffne)
    have hlt : f0 x < f0 x0 := by
      have : f0 p < f0 x0 := by linarith [hx0decomp, hpos]
      simpa [hxEq] using this
    have hf : f = f0 := by
      unfold f
      exact ite_eq_right hneg
    simpa [hf] using hlt

/-- If `C` is relatively open in its affine span, then translating by a point `c0 ∈ C` yields an
open subset of the direction submodule `(affineSpan ℝ C).direction`. -/
lemma isOpen_translate_in_direction_of_relOpen {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsModuleTopology ℝ E] {C : Set E}
    (hCrelopen : ∃ U : Set E, IsOpen U ∧ C = U ∩ (affineSpan ℝ C : Set E)) {c0 : E} (hc0 : c0 ∈ C) :
    IsOpen {v : (affineSpan ℝ C).direction | ((v : E) + c0) ∈ C} := by
  classical
  rcases hCrelopen with ⟨U, hUopen, hCeq⟩
  have hc0A : c0 ∈ (affineSpan ℝ C : Set E) := subset_affineSpan ℝ C hc0
  have hEq :
      {v : (affineSpan ℝ C).direction | ((v : E) + c0) ∈ C} =
        {v : (affineSpan ℝ C).direction | ((v : E) + c0) ∈ U} := by
    ext v
    constructor
    · intro hvC
      have hxEq :
          ((v : E) + c0 ∈ C) ↔ ((v : E) + c0 ∈ U ∩ (affineSpan ℝ C : Set E)) :=
        Iff.of_eq (congrArg (fun s : Set E => ((v : E) + c0) ∈ s) hCeq)
      exact (hxEq.1 hvC).1
    · intro hvU
      have hvA : (v : E) + c0 ∈ (affineSpan ℝ C : Set E) := by
        have : (v : E) +ᵥ c0 ∈ affineSpan ℝ C :=
          AffineSubspace.vadd_mem_of_mem_direction (s := affineSpan ℝ C) v.2 hc0A
        simpa [vadd_eq_add] using this
      have hxEq :
          ((v : E) + c0 ∈ C) ↔ ((v : E) + c0 ∈ U ∩ (affineSpan ℝ C : Set E)) :=
        Iff.of_eq (congrArg (fun s : Set E => ((v : E) + c0) ∈ s) hCeq)
      exact hxEq.2 ⟨hvU, hvA⟩
  have hcont : Continuous fun v : (affineSpan ℝ C).direction => ((v : E) + c0) := by
    exact (IsModuleTopology.toContinuousAdd ℝ E).continuous_add.comp
      (continuous_subtype_val.prodMk continuous_const)
  simpa [hEq] using! (hUopen.preimage hcont)

/-- For submodules `V` and `D` of a finite-dimensional real normed space, the quotient
map restricted from `V` to its image in the quotient by `D` is open. -/
theorem Submodule.isOpenMap_mkQ_restrict {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (V D : Submodule ℝ E) :
    IsOpenMap ((D.mkQ.comp V.subtype).codRestrict (V.map D.mkQ)
      (fun v => ⟨(v : E), v.2, rfl⟩)) := by
  -- Local instance justification (proof-local temporary data): Closedness of this particular submodule gives the quotient its Hausdorff topology for the finite-dimensional open mapping theorem.
  letI : IsClosed (D : Set E) := D.closed_of_finiteDimensional
  apply LinearMap.isOpenMap_of_finiteDimensional
  rintro ⟨y, hy⟩
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  exact ⟨⟨x, hx⟩, rfl⟩

/-- An open subset of the direction of an affine span has open image in the mapped
direction under a quotient of real coordinate space. -/
lemma isOpen_image_direction_mkQ_of_isOpen {n : Nat} (C : Set (Fin n → ℝ))
    (D : Submodule ℝ (Fin n → ℝ)) :
    let Q := (Fin n → ℝ) ⧸ D
    let π : (Fin n → ℝ) →ₗ[ℝ] Q := D.mkQ
    let V0 : Submodule ℝ (Fin n → ℝ) := (affineSpan ℝ C).direction
    let f0 : V0 →ₗ[ℝ] Q := π.comp V0.subtype
    let V : Submodule ℝ Q := Submodule.map π V0
    ∀ O : Set V0, IsOpen O →
      IsOpen ((fun v : V0 => (⟨f0 v, by exact ⟨(v : Fin n → ℝ), v.2, rfl⟩⟩ : V)) '' O) := by
  intro Q π V0 f0 V O hO
  exact (Submodule.isOpenMap_mkQ_restrict V0 D) O hO

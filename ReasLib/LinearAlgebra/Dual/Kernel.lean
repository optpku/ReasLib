/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Kernels of real linear functionals

Two nonzero real linear functionals with the same kernel are proportional.
The scalar is determined by evaluation at a vector where one functional
takes the value one. If two restrictions to a subspace have the same
kernel and both are negative at a common point, the scalar relating them
on that subspace is positive.

In a finite-dimensional real normed space, intersecting a subspace with a
functional's kernel gives a codimension-one subspace whenever the
restriction is nonzero. Any codimension-one subspace contained in that
intersection equals it.
-/

public section

/- From the stable-set facet proofs by Ziyu Wang and Zaiwen Wen. -/
/-- The kernel of a nonzero functional on a finite real coordinate space has codimension one. -/
lemma LinearMap.finrank_ker_eq_card_sub_one {V : Type*} [Fintype V] {L : (V → ℝ) →ₗ[ℝ] ℝ}
    (hL : L ≠ 0) :
    Module.finrank ℝ (LinearMap.ker L) = Fintype.card V - 1 := by
  let φ : Module.Dual ℝ (V → ℝ) := L
  have hφ : φ ≠ 0 := hL
  have hker : Module.finrank ℝ (LinearMap.ker L) + 1 = Fintype.card V := by
    simpa only [φ, Module.finrank_fintype_fun_eq_card] using φ.finrank_ker_add_one_of_ne_zero hφ
  exact Nat.eq_sub_of_add_eq hker

/-- If two real linear functionals `L` and `M` have the same kernel and `L w = 1`, then
`M` is `L` scaled by `M w`. -/
lemma LinearMap.eq_smul_of_ker_eq_of_apply_eq_one
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L M : E →ₗ[ℝ] ℝ} {w : E}
    (hker : LinearMap.ker L = LinearMap.ker M)
    (hw : L w = 1) :
    M = (M w) • L := by
  ext x
  let x₀ : E := x - (L x) • w
  have hx₀_mem_L : x₀ ∈ LinearMap.ker L := by
    refine LinearMap.mem_ker.2 ?_
    dsimp [x₀]
    rw [LinearMap.map_sub, LinearMap.map_smul, hw]
    ring
  have hx₀_mem_M : x₀ ∈ LinearMap.ker M := by
    rw [← hker]
    exact hx₀_mem_L
  have hx_split : x = x₀ + (L x) • w := by
    dsimp [x₀]
    abel
  have hx₀_eval_M : M x₀ = 0 := LinearMap.mem_ker.mp hx₀_mem_M
  calc
    M x = M (x₀ + (L x) • w) := by simpa using congrArg M hx_split
    _ = M x₀ + M ((L x) • w) := by rw [LinearMap.map_add]
    _ = 0 + (L x) * M w := by simp [hx₀_eval_M]
    _ = ((M w) • L) x := by simp [smul_eq_mul, mul_comm]

/-- If `w ∈ D` and `L w = 1`, the kernel cut `D ⊓ LinearMap.ker L` has codimension
one in `D`. -/
theorem submodule_finrank_inf_ker_add_one_of_eval_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (D : Submodule ℝ E) (L : E →ₗ[ℝ] ℝ) {w : E}
    (hwD : w ∈ D) (hw : L w = 1) :
    Module.finrank ℝ ↥(D ⊓ LinearMap.ker L) + 1 = Module.finrank ℝ ↥D := by
  have hne : L.domRestrict D ≠ 0 := by
    -- Evaluating the restricted map on the chosen witness prevents it from vanishing.
    intro hzero
    have hvalue := congrArg (fun f : D →ₗ[ℝ] ℝ ↦ f ⟨w, hwD⟩) hzero
    simp [LinearMap.domRestrict_apply, hw] at hvalue
  have hdim :
      Module.finrank ℝ ↥(LinearMap.ker (L.domRestrict D)) + 1 =
        Module.finrank ℝ ↥D := by
    simpa using Module.Dual.finrank_ker_add_one_of_ne_zero (f := L.domRestrict D) hne
  have hmap :
      (LinearMap.ker (L.domRestrict D)).map D.subtype = D ⊓ LinearMap.ker L := by
    rw [LinearMap.ker_domRestrict, Submodule.map_comap_subtype]
  have hfin :
      Module.finrank ℝ ↥(D ⊓ LinearMap.ker L) =
        Module.finrank ℝ ↥(LinearMap.ker (L.domRestrict D)) := by
    -- The subtype embedding identifies the restricted kernel with the ambient kernel cut.
    rw [← hmap]
    exact Submodule.finrank_map_subtype_eq (R := ℝ) (p := D)
      (q := LinearMap.ker (L.domRestrict D))
  calc
    Module.finrank ℝ ↥(D ⊓ LinearMap.ker L) + 1
        = Module.finrank ℝ ↥(LinearMap.ker (L.domRestrict D)) + 1 := by
            rw [hfin]
    _ = Module.finrank ℝ ↥D := hdim

/-- Equality of the ambient kernel cuts `D ⊓ ker L` pulls back to
equality of the subtype kernels of the restricted maps. -/
lemma LinearMap.ker_domRestrict_eq_of_inf_ker_eq
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Submodule ℝ E)
    (L₁ L₂ : E →ₗ[ℝ] ℝ)
    (hinf : D ⊓ LinearMap.ker L₁ = D ⊓ LinearMap.ker L₂) :
    LinearMap.ker (L₁.domRestrict D) = LinearMap.ker (L₂.domRestrict D) := by
  have hmap₁ :
      (LinearMap.ker (L₁.domRestrict D)).map D.subtype = D ⊓ LinearMap.ker L₁ := by
    -- Rewrite the restricted kernel in the ambient module where the comparison is stable.
    rw [LinearMap.ker_domRestrict, Submodule.map_comap_subtype]
  have hmap₂ :
      (LinearMap.ker (L₂.domRestrict D)).map D.subtype = D ⊓ LinearMap.ker L₂ := by
    -- The same normalization applies to the second restricted functional.
    rw [LinearMap.ker_domRestrict, Submodule.map_comap_subtype]
  -- Pull the ambient equality back through the injective subtype embedding.
  apply Submodule.map_injective_of_injective D.subtype_injective
  calc
    (LinearMap.ker (L₁.domRestrict D)).map D.subtype = D ⊓ LinearMap.ker L₁ := hmap₁
    _ = D ⊓ LinearMap.ker L₂ := hinf
    _ = (LinearMap.ker (L₂.domRestrict D)).map D.subtype := hmap₂.symm

/-- A codimension-one submodule of `D` contained in the kernel of `L` equals the kernel cut
of `D` by `L` if `L` is nonzero at some point of `D`. -/
lemma Submodule.eq_inf_ker_of_finrank_add_one_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F D : Submodule ℝ E)
    (L : E →ₗ[ℝ] ℝ)
    (hFD : F ≤ D)
    (hFker : F ≤ LinearMap.ker L)
    (hcodim : Module.finrank ℝ F + 1 = Module.finrank ℝ D)
    {w : E}
    (hwD : w ∈ D)
    (hw_ne : L w ≠ 0) :
    F = D ⊓ LinearMap.ker L := by
  let wOne : E := (L w)⁻¹ • w
  have hwOneD : wOne ∈ D := by
    exact D.smul_mem (L w)⁻¹ hwD
  have hwOne_eval : L wOne = 1 := by
    dsimp [wOne]
    simp [hw_ne]
  have hinter_codim :
      Module.finrank ℝ ↥(D ⊓ LinearMap.ker L) + 1 = Module.finrank ℝ ↥D :=
    submodule_finrank_inf_ker_add_one_of_eval_one D L hwOneD hwOne_eval
  have hfinrank :
      Module.finrank ℝ F = Module.finrank ℝ ↥(D ⊓ LinearMap.ker L) := by
    omega
  -- Both the ambient-direction and kernel conditions hold on every direction of `F`.
  exact Submodule.eq_of_le_of_finrank_eq (fun v hv ↦ ⟨hFD hv, hFker hv⟩) hfinrank

/-- Two real linear functionals with the same kernel cut on a submodule and a common point of
strict negativity on that submodule are positive scalar multiples there. -/
lemma LinearMap.exists_pos_smul_on_submodule_of_inf_ker_eq
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Submodule ℝ E)
    (f g : E →ₗ[ℝ] ℝ)
    {w : E}
    (hwD : w ∈ D)
    (hfw : f w < 0)
    (hgw : g w < 0)
    (hker : D ⊓ LinearMap.ker f = D ⊓ LinearMap.ker g) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ {x : E}, x ∈ D → f x = lam * g x := by
  let lam : ℝ := f w / g w
  have hgw_ne : g w ≠ 0 := ne_of_lt hgw
  have hlam_pos : 0 < lam := by
    dsimp [lam]
    exact div_pos_of_neg_of_neg hfw hgw
  refine ⟨lam, hlam_pos, ?_⟩
  intro x hxD
  let z : E := x - (g x / g w) • w
  have hzD : z ∈ D := by
    dsimp [z]
    exact D.sub_mem hxD (D.smul_mem _ hwD)
  have hzg : g z = 0 := by
    dsimp [z]
    simp only [map_sub, map_smul, smul_eq_mul]
    field_simp
    ring
  have hz_common : z ∈ D ⊓ LinearMap.ker g := ⟨hzD, hzg⟩
  have hzf : f z = 0 := by
    have hz_common' : z ∈ D ⊓ LinearMap.ker f := by
      rw [hker]
      exact hz_common
    exact hz_common'.2
  have hrelation : f x - (g x / g w) * f w = 0 := by
    simpa only [z, map_sub, map_smul, smul_eq_mul] using hzf
  -- Solving the one-dimensional quotient relation gives the common positive scale.
  calc
    f x = (g x / g w) * f w := by linarith
    _ = lam * g x := by
      dsimp [lam]
      field_simp

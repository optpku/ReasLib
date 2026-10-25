/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

universe u

open scoped Pointwise Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A linear functional dominated by the sum of two positively homogeneous subadditive functions
splits into linear functionals dominated by the respective functions. -/
lemma exists_linearSplit_le_sublinearSum
    {p₁ p₂ : E → ℝ} {g : Module.Dual ℝ E}
    (hp₁_hom : ∀ a : ℝ, 0 < a → ∀ v : E, p₁ (a • v) = a * p₁ v)
    (hp₁_add : ∀ u v : E, p₁ (u + v) ≤ p₁ u + p₁ v)
    (hp₂_hom : ∀ a : ℝ, 0 < a → ∀ v : E, p₂ (a • v) = a * p₂ v)
    (hp₂_add : ∀ u v : E, p₂ (u + v) ≤ p₂ u + p₂ v)
    (hg : ∀ d : E, g d ≤ p₁ d + p₂ d) :
    ∃ g₁ g₂ : Module.Dual ℝ E,
      g = g₁ + g₂ ∧
        (∀ d : E, g₁ d ≤ p₁ d) ∧
        ∀ d : E, g₂ d ≤ p₂ d := by
  let diag : Submodule ℝ (E × E) := {
    carrier := {z : E × E | z.1 = z.2}
    zero_mem' := by simp
    add_mem' := by
      intro z w hz hw
      change z.1 = z.2 at hz
      change w.1 = w.2 at hw
      simp [hz, hw]
    smul_mem' := by
      intro a z hz
      change z.1 = z.2 at hz
      simp [hz] }
  let φ : (E × E) →ₗ.[ℝ] ℝ := {
    domain := diag
    toFun := {
      toFun := fun z ↦ g (z : E × E).1
      map_add' := by
        intro z w
        simp
      map_smul' := by
        intro a z
        simp } }
  let N : E × E → ℝ := fun z ↦ p₁ z.1 + p₂ z.2
  have hN_hom : ∀ a : ℝ, 0 < a → ∀ z : E × E, N (a • z) = a * N z := by
    intro a ha z
    -- The product majorant is positively homogeneous because each coordinate majorant is.
    calc
      N (a • z) = p₁ (a • z.1) + p₂ (a • z.2) := by rfl
      _ = a * p₁ z.1 + a * p₂ z.2 := by rw [hp₁_hom a ha, hp₂_hom a ha]
      _ = a * N z := by ring
  have hN_add : ∀ z w : E × E, N (z + w) ≤ N z + N w := by
    intro z w
    -- Subadditivity on each coordinate gives subadditivity on the product.
    calc
      N (z + w) = p₁ (z.1 + w.1) + p₂ (z.2 + w.2) := by rfl
      _ ≤ (p₁ z.1 + p₁ w.1) + (p₂ z.2 + p₂ w.2) := by
        exact add_le_add (hp₁_add z.1 w.1) (hp₂_add z.2 w.2)
      _ = N z + N w := by ring
  have hφ_le : ∀ z : φ.domain, φ z ≤ N z := by
    intro z
    -- On the diagonal subspace, the domination hypothesis reads exactly `g d ≤ p₁ d + p₂ d`.
    have hz : (z : E × E).1 = (z : E × E).2 := z.2
    simpa [φ, N, hz] using hg (z : E × E).1
  obtain ⟨G, hG_ext, hG_le⟩ := exists_extension_of_le_sublinear φ N hN_hom hN_add hφ_le
  let g₁ : Module.Dual ℝ E := G.comp (LinearMap.inl ℝ E E)
  let g₂ : Module.Dual ℝ E := G.comp (LinearMap.inr ℝ E E)
  have hp₁_zero : p₁ (0 : E) = 0 := by
    have hzero : p₁ (0 : E) = 2 * p₁ (0 : E) := by
      simpa using hp₁_hom 2 (by norm_num) (0 : E)
    linarith
  have hp₂_zero : p₂ (0 : E) = 0 := by
    have hzero : p₂ (0 : E) = 2 * p₂ (0 : E) := by
      simpa using hp₂_hom 2 (by norm_num) (0 : E)
    linarith
  have hg_diag : ∀ d : E, G (d, d) = g d := by
    intro d
    let z : diag := ⟨(d, d), rfl⟩
    simpa [φ, z] using hG_ext z
  have hg_eq : g = g₁ + g₂ := by
    ext d
    -- The extension equals `g` on the diagonal and splits across the two coordinate axes.
    have hpair : ((d, d) : E × E) = ((d, (0 : E)) : E × E) + (0, d) := by
      ext <;> simp
    calc
      g d = G (d, d) := by symm; exact hg_diag d
      _ = G (((d, (0 : E)) : E × E) + (0, d)) := by rw [hpair]
      _ = G (d, (0 : E)) + G (0, d) := by rw [map_add]
      _ = g₁ d + g₂ d := by rfl
  have hg₁_le : ∀ d : E, g₁ d ≤ p₁ d := by
    intro d
    -- Evaluate the global domination on the first coordinate axis.
    simpa [g₁, N, hp₂_zero] using hG_le (d, (0 : E))
  have hg₂_le : ∀ d : E, g₂ d ≤ p₂ d := by
    intro d
    -- Evaluate the global domination on the second coordinate axis.
    simpa [g₂, N, hp₁_zero] using hG_le ((0 : E), d)
  exact ⟨g₁, g₂, hg_eq, hg₁_le, hg₂_le⟩

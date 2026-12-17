/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Topology.Sequences

/-!
# Limits of real eigenvalues

On a space with compact unit sphere, take a convergent subsequence of unit
eigenvectors. The argument does not require a continuous choice of eigenvectors.
-/

public section

open Filter Topology

/-- For a norm-convergent sequence of real linear operators, a convergent sequence
of real eigenvalues limits to an eigenvalue if the unit sphere is compact. -/
theorem Module.End.HasEigenvalue.of_tendsto_of_compact_sphere
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℕ → E →L[ℝ] E} {A : E →L[ℝ] E} {μ : ℕ → ℝ} {r : ℝ}
    (hcompact : IsCompact (Metric.sphere (0 : E) 1))
    (hT : Tendsto T atTop (𝓝 A)) (hμ : Tendsto μ atTop (𝓝 r))
    (he : ∀ k, Module.End.HasEigenvalue (T k).toLinearMap (μ k)) :
    Module.End.HasEigenvalue A.toLinearMap r := by
  choose v hv using fun k => (he k).exists_hasEigenvector
  let u := fun k => ‖v k‖⁻¹ • v k
  have hunit (k : ℕ) : u k ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    have hk := norm_ne_zero_iff.mpr (hv k).2
    simp [u, norm_smul, hk]
  obtain ⟨w, hw, φ, hφ, hu⟩ := hcompact.tendsto_subseq hunit
  have hw0 : w ≠ 0 := by
    rw [Metric.mem_sphere, dist_zero_right] at hw
    exact norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
  have hTu (k : ℕ) : T k (u k) = μ k • u k :=
    Module.End.mem_eigenspace_iff.mp
      ((Module.End.eigenspace (T k).toLinearMap (μ k)).smul_mem (‖v k‖⁻¹) (hv k).1)
  have hleft : Tendsto (fun k => T (φ k) (u (φ k))) atTop (𝓝 (A w)) :=
    (Continuous.clm_apply continuous_fst continuous_snd).continuousAt.tendsto.comp
      ((hT.comp hφ.tendsto_atTop).prodMk_nhds hu)
  have hright : Tendsto (fun k => T (φ k) (u (φ k))) atTop (𝓝 (r • w)) := by
    simpa only [hTu, Function.comp_def] using (hμ.comp hφ.tendsto_atTop).smul hu
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := w)
    ⟨Module.End.mem_eigenspace_iff.mpr (tendsto_nhds_unique hleft hright), hw0⟩

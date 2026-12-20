/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Second countability of the one-point compactification

The one-point compactification of a locally compact, second-countable Hausdorff
space is second countable. A countable basis consists of the images of a countable
basis of the original space together with the complements of the images of a
compact exhaustion. These complements form a neighborhood basis at infinity.
-/

public section

open Filter Set Topology

universe u

namespace OnePoint

/-- The one-point compactification of a locally compact second-countable Hausdorff space is
second countable. -/
instance instSecondCountableTopology
    {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [SecondCountableTopology X] :
    SecondCountableTopology (OnePoint X) := by
  let K : CompactExhaustion X := CompactExhaustion.choice X
  obtain ⟨bX, hbX_count, -, hbX_basis⟩ := TopologicalSpace.exists_countable_basis X
  let Binf : Set (Set (OnePoint X)) :=
    {s | ∃ n : ℕ, s = (((↑) : X → OnePoint X) '' (K n : Set X))ᶜ}
  let B : Set (Set (OnePoint X)) :=
    ((fun s : Set X ↦ ((↑) : X → OnePoint X) '' s) '' bX) ∪ Binf
  have hBopen : ∀ s ∈ B, IsOpen s := by
    intro s hs
    rcases hs with hs | hs
    · rcases hs with ⟨u, hu, rfl⟩
      -- Proof comment: the `X`-side basis sets stay open after applying the open embedding
      -- `X ↪ OnePoint X`.
      exact OnePoint.isOpen_image_coe.2 (hbX_basis.isOpen hu)
    · rcases hs with ⟨n, rfl⟩
      -- Proof comment: neighborhoods of `∞` come from complements of compact exhaustion pieces.
      exact (OnePoint.isClosed_image_coe.mpr ⟨(K.isCompact n).isClosed, K.isCompact n⟩).isOpen_compl
  have hBnhds : ∀ x u, x ∈ u → IsOpen u → ∃ v ∈ B, x ∈ v ∧ v ⊆ u := by
    intro x u hx hu
    cases x using OnePoint.rec with
    | infty =>
        have hu_nhds : u ∈ 𝓝 (OnePoint.infty : OnePoint X) := hu.mem_nhds hx
        obtain ⟨t, htc, htu⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hu_nhds
        rcases htc with ⟨_, htcompact⟩
        rcases K.exists_superset_of_isCompact htcompact with ⟨n, htn⟩
        refine ⟨(((↑) : X → OnePoint X) '' (K n : Set X))ᶜ, Or.inr ⟨n, rfl⟩, ?_, ?_⟩
        · -- Proof comment: `∞` is never in the embedded copy of `X`.
          simp [OnePoint.coe_ne_infty]
        · -- Proof comment: once a compact set is absorbed by some exhaustion piece, the
          -- corresponding complement neighborhood of `∞` is already contained in `u`.
          have himage : ((↑) : X → OnePoint X) '' t ⊆ ((↑) : X → OnePoint X) '' (K n : Set X) := by
            intro y hy
            rcases hy with ⟨z, hz, rfl⟩
            exact ⟨z, htn hz, rfl⟩
          have hsubset :
              (((↑) : X → OnePoint X) '' (K n : Set X))ᶜ ⊆
                ((↑) '' tᶜ : Set (OnePoint X)) ∪ {OnePoint.infty} := by
            simpa [OnePoint.compl_image_coe] using Set.compl_subset_compl.2 himage
          exact hsubset.trans htu
    | coe x =>
        have hu_pre : IsOpen (((↑) : X → OnePoint X) ⁻¹' u) :=
          OnePoint.continuous_coe.isOpen_preimage _ hu
        have hx_pre : x ∈ ((↑) : X → OnePoint X) ⁻¹' u := by
          simpa using hx
        rcases hbX_basis.exists_subset_of_mem_open hx_pre hu_pre with ⟨v, hv, hxv, hvu⟩
        refine ⟨((↑) : X → OnePoint X) '' v, Or.inl ⟨v, hv, rfl⟩, by simpa using hxv, ?_⟩
        -- Proof comment: inside the open copy of `X`, the ambient neighborhood basis is just the
        -- transported countable basis of `X`.
        intro y hy
        rcases hy with ⟨z, hz, rfl⟩
        exact hvu hz
  have hBbasis : TopologicalSpace.IsTopologicalBasis B :=
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds hBopen hBnhds
  have hBinf_eq :
      Binf = Set.range (fun n : ℕ => (((↑) : X → OnePoint X) '' (K n : Set X))ᶜ) := by
    ext s
    simp [Binf, eq_comm]
  have hBinf_count : Binf.Countable := by
    rw [hBinf_eq]
    exact Set.countable_range _
  exact hBbasis.secondCountableTopology ((hbX_count.image _).union hBinf_count)

end OnePoint

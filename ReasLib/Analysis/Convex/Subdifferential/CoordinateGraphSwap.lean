/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.CyclicMonotonicity
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.AppendCoordinates
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Swapping coordinate blocks in monotone graphs

`ERealConvex.swapSecondBlocks` exchanges the second primal and dual blocks
of a graph point and keeps the first blocks fixed. The swap is an involution
and preserves the dot product of the primal and dual differences between
any two graph points.

Pulling back the graph of a set-valued map along the swap therefore
preserves monotonicity. It also preserves maximal monotonicity, since the
same swap transports any monotone enlargement back to an enlargement of
the original graph.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 37.
-/

@[expose] public section

namespace ERealConvex

variable {m n : ℕ}

/-- Exchange the second blocks of the primal and dual vectors of a packed graph point. -/
def swapSecondBlocks :
    ((Fin (m + n) → ℝ) × (Fin (m + n) → ℝ)) →
      ((Fin (m + n) → ℝ) × (Fin (m + n) → ℝ)) :=
  fun p =>
    let xBlocks := (Fin.appendHomeomorph (X := ℝ) m n).symm p.1
    let yBlocks := (Fin.appendHomeomorph (X := ℝ) m n).symm p.2
    (Fin.append xBlocks.1 yBlocks.2, Fin.append yBlocks.1 xBlocks.2)

/-- Pull back the graph of a packed set-valued map along the second-block swap. -/
def swapSecondBlocksTransport
    (T : (Fin (m + n) → ℝ) → Set (Fin (m + n) → ℝ)) :
    (Fin (m + n) → ℝ) → Set (Fin (m + n) → ℝ) :=
  fun x =>
    {y |
      let q := swapSecondBlocks (m := m) (n := n) (x, y)
      q.2 ∈ T q.1}

/-- On concatenated coordinates the swap exchanges the two trailing blocks. -/
theorem swapSecondBlocks_append (u a : Fin m → ℝ) (v b : Fin n → ℝ) :
    swapSecondBlocks (m := m) (n := n) (Fin.append u v, Fin.append a b) =
      (Fin.append u b, Fin.append a v) := by
  have h₁ : (Fin.appendHomeomorph (X := ℝ) m n).symm (Fin.append u v) = (u, v) :=
    (Fin.appendHomeomorph (X := ℝ) m n).symm_apply_apply (u, v)
  have h₂ : (Fin.appendHomeomorph (X := ℝ) m n).symm (Fin.append a b) = (a, b) :=
    (Fin.appendHomeomorph (X := ℝ) m n).symm_apply_apply (a, b)
  simp only [swapSecondBlocks, h₁, h₂]

private theorem append_sub_blocks (u a : Fin m → ℝ) (v b : Fin n → ℝ) :
    Fin.append u v - Fin.append a b = Fin.append (u - a) (v - b) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [Pi.sub_apply]

/-- Swapping the second blocks twice restores the original packed graph coordinates. -/
lemma swapSecondBlocks_involutive :
    Function.Involutive (swapSecondBlocks (m := m) (n := n)) := by
  rintro ⟨x, y⟩
  obtain ⟨⟨x₁, x₂⟩, rfl⟩ := (Fin.appendHomeomorph (X := ℝ) m n).surjective x
  obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (Fin.appendHomeomorph (X := ℝ) m n).surjective y
  change swapSecondBlocks (m := m) (n := n)
      (swapSecondBlocks (m := m) (n := n) (Fin.append x₁ x₂, Fin.append y₁ y₂)) =
    (Fin.append x₁ x₂, Fin.append y₁ y₂)
  rw [swapSecondBlocks_append, swapSecondBlocks_append]

/-- The second-block swap preserves the dot product of the primal and dual differences
of two packed graph points. -/
lemma swapSecondBlocks_preserves_pairing
    (p q : ((Fin (m + n) → ℝ) × (Fin (m + n) → ℝ))) :
    dotProduct
        ((swapSecondBlocks (m := m) (n := n) p).1 -
          (swapSecondBlocks (m := m) (n := n) q).1)
        ((swapSecondBlocks (m := m) (n := n) p).2 -
          (swapSecondBlocks (m := m) (n := n) q).2) =
      dotProduct (p.1 - q.1) (p.2 - q.2) := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨x', y'⟩
  obtain ⟨⟨x₁, x₂⟩, rfl⟩ := (Fin.appendHomeomorph (X := ℝ) m n).surjective x
  obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (Fin.appendHomeomorph (X := ℝ) m n).surjective y
  obtain ⟨⟨x₁', x₂'⟩, rfl⟩ := (Fin.appendHomeomorph (X := ℝ) m n).surjective x'
  obtain ⟨⟨y₁', y₂'⟩, rfl⟩ := (Fin.appendHomeomorph (X := ℝ) m n).surjective y'
  have hx : (Fin.appendHomeomorph (X := ℝ) m n) (x₁, x₂) = Fin.append x₁ x₂ := rfl
  have hy : (Fin.appendHomeomorph (X := ℝ) m n) (y₁, y₂) = Fin.append y₁ y₂ := rfl
  have hx' : (Fin.appendHomeomorph (X := ℝ) m n) (x₁', x₂') = Fin.append x₁' x₂' := rfl
  have hy' : (Fin.appendHomeomorph (X := ℝ) m n) (y₁', y₂') = Fin.append y₁' y₂' := rfl
  simp only [hx, hy, hx', hy']
  -- Split both packed pairings into their first and second coordinate blocks.
  rw [swapSecondBlocks_append, swapSecondBlocks_append]
  dsimp only
  simp only [append_sub_blocks, Fin.dotProduct_append_blocks,
    Fin.append_left, Fin.append_right]
  rw [dotProduct_comm (y₂ - y₂') (x₂ - x₂')]

/-- Pulling back a monotone graph along the second-block swap preserves monotonicity. -/
lemma swapSecondBlocks_preserves_monotone
    (T : (Fin (m + n) → ℝ) → Set (Fin (m + n) → ℝ))
    (hT : IsMonotoneMultivaluedMapping T) :
    IsMonotoneMultivaluedMapping
      (swapSecondBlocksTransport (m := m) (n := n) T) := by
  intro x y u v hu hv
  -- Read `u` and `v` as graph points of the swapped transport and pull them back to `T`.
  have hPulled :=
    hT (show
        (swapSecondBlocks (m := m) (n := n) (x, u)).2 ∈
          T ((swapSecondBlocks (m := m) (n := n) (x, u)).1) from hu)
      (show
        (swapSecondBlocks (m := m) (n := n) (y, v)).2 ∈
          T ((swapSecondBlocks (m := m) (n := n) (y, v)).1) from hv)
  -- The algebraic swap leaves the monotonicity pairing unchanged.
  simpa [swapSecondBlocks_preserves_pairing (m := m) (n := n)
    (p := (y, v)) (q := (x, u))] using hPulled

/-- Pulling back a maximal monotone graph along the second-block swap preserves maximality. -/
lemma swapSecondBlocks_preserves_maximalMonotone
    (T : (Fin (m + n) → ℝ) → Set (Fin (m + n) → ℝ))
    (hT : Maximal IsMonotoneMultivaluedMapping T) :
    Maximal IsMonotoneMultivaluedMapping
      (swapSecondBlocksTransport (m := m) (n := n) T) := by
  rcases hT with ⟨hTmono, hTmax⟩
  constructor
  · -- Monotonicity transports directly through the pairing-preserving swap.
    exact
      swapSecondBlocks_preserves_monotone
        (m := m) (n := n) T hTmono
  · intro S hSmono hSubset x
    let S' :
        (Fin (m + n) → ℝ) → Set (Fin (m + n) → ℝ) :=
      swapSecondBlocksTransport (m := m) (n := n) S
    have hS'mono : IsMonotoneMultivaluedMapping S' :=
      swapSecondBlocks_preserves_monotone
        (m := m) (n := n) S hSmono
    have hTS' : ∀ z : Fin (m + n) → ℝ, T z ⊆ S' z := by
      intro z u hu
      have hswap :
          swapSecondBlocks (m := m) (n := n)
              (swapSecondBlocks (m := m) (n := n) (z, u)) =
            (z, u) :=
        swapSecondBlocks_involutive (m := m) (n := n) (z, u)
      -- A point of `T` becomes a point of `transport T`, hence of `S`, after one swap.
      have hInTransport :
          (swapSecondBlocks (m := m) (n := n) (z, u)).2 ∈
            swapSecondBlocksTransport (m := m) (n := n) T
              ((swapSecondBlocks (m := m) (n := n) (z, u)).1) := by
        simpa [swapSecondBlocksTransport, hswap]
          using hu
      have hInS :
          (swapSecondBlocks (m := m) (n := n) (z, u)).2 ∈
            S ((swapSecondBlocks (m := m) (n := n) (z, u)).1) :=
        hSubset _ hInTransport
      -- Swap back once more to see that `u` lies in the transported enlargement.
      simpa [S', swapSecondBlocksTransport, hswap]
        using hInS
    have hS'LeT : ∀ z : Fin (m + n) → ℝ, S' z ⊆ T z :=
      hTmax hS'mono hTS'
    intro u hu
    have hswap :
        swapSecondBlocks (m := m) (n := n)
            (swapSecondBlocks (m := m) (n := n) (x, u)) =
          (x, u) :=
      swapSecondBlocks_involutive (m := m) (n := n) (x, u)
    -- Apply maximality to the swapped enlargement and then transport the conclusion back.
    have hInS' :
        (swapSecondBlocks (m := m) (n := n) (x, u)).2 ∈
          S' ((swapSecondBlocks (m := m) (n := n) (x, u)).1) := by
      simpa [S', swapSecondBlocksTransport, hswap]
        using hu
    have hInT :
        (swapSecondBlocks (m := m) (n := n) (x, u)).2 ∈
          T ((swapSecondBlocks (m := m) (n := n) (x, u)).1) :=
      hS'LeT _ hInS'
    simpa [swapSecondBlocksTransport] using hInT

end ERealConvex

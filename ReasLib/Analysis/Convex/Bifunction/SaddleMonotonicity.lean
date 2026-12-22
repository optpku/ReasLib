/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Differentiability
public import ReasLib.Analysis.Convex.Subdifferential.CoordinateGraphSwap
public import ReasLib.Analysis.Convex.Subdifferential.CoordinateMaximalMonotone

/-!
# Maximal monotonicity of signed saddle subdifferentials

For a concave-convex kernel on real coordinate spaces, the signed subdifferential
concatenates the negated first-variable supergradients with the second-variable
subgradients. This mapping is maximal monotone if its graph is obtained from the
subdifferential graph of a closed proper convex function by exchanging the second
blocks of the input and output.

At a finite point of differentiability of the packed kernel, the signed
subdifferential consists of the signed gradient alone. For an everywhere finite
and differentiable kernel, this identifies the two mappings and transfers maximal
monotonicity to the singleton-valued signed gradient.
-/

@[expose] public section

namespace Bifunction

open ERealConvex

variable {m n : ℕ}

/-- The signed packed subdifferential of a kernel sends `(u, v)` to the concatenations
of the negatives of its first-slice supergradients with its second-slice subgradients. -/
def signedPackedSubdifferential (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    (Fin (m + n) → ℝ) → Set (Fin (m + n) → ℝ) :=
  fun x =>
    let uv := (Fin.appendHomeomorph (X := ℝ) m n).symm x
    {y |
      let ab := (Fin.appendHomeomorph (X := ℝ) m n).symm y
      (-ab.1, ab.2) ∈ productSubdifferentialAt K uv.1 uv.2}

/-- A concatenated vector belongs to the signed subdifferential fiber exactly when negating
its first block gives a pair in the product subdifferential. -/
theorem mem_signedPackedSubdifferential_iff (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (u a : Fin m → ℝ) (v b : Fin n → ℝ) :
    Fin.append a b ∈ signedPackedSubdifferential K (Fin.append u v) ↔
      (-a, b) ∈ productSubdifferentialAt K u v := by
  have hu : (Fin.appendHomeomorph (X := ℝ) m n).symm (Fin.append u v) = (u, v) :=
    (Fin.appendHomeomorph (X := ℝ) m n).symm_apply_apply (u, v)
  have ha : (Fin.appendHomeomorph (X := ℝ) m n).symm (Fin.append a b) = (a, b) :=
    (Fin.appendHomeomorph (X := ℝ) m n).symm_apply_apply (a, b)
  simp only [signedPackedSubdifferential, Set.mem_ofPred_eq, hu, ha]

/-- The signed subdifferential is maximal monotone if its graph is the second-block swap
of the coordinate subdifferential graph of a closed proper convex function. -/
theorem signedPackedSubdifferential_maximalMonotone_of_graph
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (f : (Fin (m + n) → ℝ) → EReal)
    (hfClosed : ERealFunction.ClosedConvexFunction f)
    (hfProper : ProperConvexFunctionOn Set.univ f)
    (hGraph : ∀ x y, y ∈ signedPackedSubdifferential K x ↔
      let q := swapSecondBlocks (m := m) (n := n) (x, y)
      IsEuclideanSubgradientAt f q.1 q.2) :
    Maximal IsMonotoneMultivaluedMapping (signedPackedSubdifferential K) := by
  have hEq : signedPackedSubdifferential K =
      swapSecondBlocksTransport (m := m) (n := n)
        (fun x => {y | IsEuclideanSubgradientAt f x y}) := by
    funext x
    exact Set.ext (hGraph x)
  rw [hEq]
  exact swapSecondBlocks_preserves_maximalMonotone _
    (coordinateSubdifferential_maximalMonotone f hfClosed hfProper)

/-- The singleton-valued signed packed gradient concatenates the negated first gradient
block with the second gradient block. -/
noncomputable def signedPackedGradient (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    (Fin (m + n) → ℝ) → Set (Fin (m + n) → ℝ) :=
  fun x =>
    let uv := (Fin.appendHomeomorph (X := ℝ) m n).symm x
    let grad := packedGradientAt K uv.1 uv.2
    {Fin.append (-grad.1) grad.2}

/-- At a finite packed differentiability point of a globally concave-convex kernel,
the signed subdifferential fiber is the signed gradient singleton. -/
theorem signedPackedSubdifferential_eq_signedPackedGradient
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hK : (∀ v, ConvexFunction (fun u => -K u v)) ∧ ∀ u, ConvexFunction (K u))
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (_hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hDiff : is_differentiable_at (bifunctionGraphFunction K) (Fin.append u v)) :
    signedPackedSubdifferential K (Fin.append u v) =
      signedPackedGradient K (Fin.append u v) := by
  let grad := packedGradientAt K u v
  obtain ⟨⟨hFirst, hFirstUnique⟩, ⟨hSecond, hSecondUnique⟩⟩ :=
    uniquePartials_of_packedDifferentiable hK hDiff
  have huv : (Fin.appendHomeomorph (X := ℝ) m n).symm (Fin.append u v) = (u, v) :=
    (Fin.appendHomeomorph (X := ℝ) m n).symm_apply_apply (u, v)
  have hGradient : signedPackedGradient K (Fin.append u v) =
      {Fin.append (-grad.1) grad.2} := by
    simp only [signedPackedGradient, huv, grad]
  rw [hGradient]
  ext y
  obtain ⟨⟨a, b⟩, rfl⟩ := (Fin.appendHomeomorph (X := ℝ) m n).surjective y
  change Fin.append a b ∈ signedPackedSubdifferential K (Fin.append u v) ↔
    Fin.append a b ∈ ({Fin.append (-grad.1) grad.2} : Set (Fin (m + n) → ℝ))
  constructor
  · intro hy
    have hp := mem_productSubdifferentialAt.mp
      ((mem_signedPackedSubdifferential_iff K u a v b).mp hy)
    have ha : a = -grad.1 := by
      simpa only [neg_neg] using congrArg Neg.neg (hFirstUnique (-a) hp.1)
    have hb : b = grad.2 := hSecondUnique b hp.2
    simp only [ha, hb, Set.mem_singleton_iff]
  · intro hy
    rw [Set.mem_singleton_iff.mp hy]
    exact (mem_signedPackedSubdifferential_iff K u (-grad.1) v grad.2).mpr
      (mem_productSubdifferentialAt.mpr (by simpa only [neg_neg] using And.intro hFirst hSecond))

/-- For an everywhere finite and packed differentiable concave-convex kernel,
maximal monotonicity of the signed subdifferential implies maximal monotonicity
of the singleton-valued signed gradient. -/
theorem signedPackedGradient_maximalMonotone
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hK : (∀ v, ConvexFunction (fun u => -K u v)) ∧ ∀ u, ConvexFunction (K u))
    (hFinite : ∀ u v, K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hDiff : ∀ u v, is_differentiable_at (bifunctionGraphFunction K) (Fin.append u v))
    (hMax : Maximal IsMonotoneMultivaluedMapping (signedPackedSubdifferential K)) :
    Maximal IsMonotoneMultivaluedMapping (signedPackedGradient K) := by
  have hEq : signedPackedSubdifferential K = signedPackedGradient K := by
    funext x
    obtain ⟨⟨u, v⟩, rfl⟩ := (Fin.appendHomeomorph (X := ℝ) m n).surjective x
    exact signedPackedSubdifferential_eq_signedPackedGradient K hK (hFinite u v) (hDiff u v)
  rwa [← hEq]

end Bifunction

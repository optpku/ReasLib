/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.CoordinateMoreau
public import ReasLib.Analysis.Convex.Conjugate.CoordinateSubgradient
import ReasLib.Analysis.Convex.Subdifferential.CyclicMonotonicity
import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Ball
import ReasLib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Proximal maps on real coordinate spaces

For a closed proper convex function `f`, `ERealConvex.coordinateProx` sends
`z` to the unique minimizer of `f x + ‖z - x‖² / 2), using the Euclidean norm.
The residual is the proximal point of the Fenchel conjugate at `z` and is
a subgradient of `f` at the primal proximal point. This pair is the unique
point of the subdifferential graph whose components sum to `z`.

The proximal map is nonexpansive in Euclidean distance. Addition gives a
homeomorphism from the subdifferential graph to the coordinate space, with
inverse given by the proximal point and its residual.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 31.
-/

@[expose] public section

open scoped Topology Matrix

namespace ERealConvex

/-- A closed proper convex function has a minimizer for its quadratic Moreau envelope at every
point. -/
lemma exists_coordinateMoreauAttainer {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    ∀ z : Fin n → ℝ, ∃ x : Fin n → ℝ, AttainsCoordinateMoreauEnvelopeAt f z x := by
  intro z
  exact (coordinateMoreau_decomposition f hf_closed hf_proper z).2.2.2.1.exists

/-- A closed proper convex function has a minimizer for the quadratic Moreau envelope of its
Fenchel conjugate at every point. -/
lemma exists_conjugateCoordinateMoreauAttainer {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    ∀ z : Fin n → ℝ,
      ∃ xStar : Fin n → ℝ,
        AttainsCoordinateMoreauEnvelopeAt (fenchelConjugate f) z xStar := by
  intro z
  exact (coordinateMoreau_decomposition f hf_closed hf_proper z).2.2.2.2.1.exists

/-- The proximation operator `prox(z | f)`, defined as a chosen minimizer of
`x ↦ f x + |z - x|^2 / 2`. -/
noncomputable def coordinateProx {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (z : Fin n → ℝ) : Fin n → ℝ :=
  Classical.choose (exists_coordinateMoreauAttainer (n := n) f hf_closed hf_proper z)

/-- A chosen minimizer of the quadratic Moreau envelope of the Fenchel conjugate `f⋆`, using
closedness and properness witnesses for `f`. By uniqueness it equals the coordinate proximal
point of `f⋆` formed using the derived closedness and properness witnesses. -/
noncomputable def conjugateCoordinateProx {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (z : Fin n → ℝ) : Fin n → ℝ :=
  Classical.choose
    (exists_conjugateCoordinateMoreauAttainer (n := n) f hf_closed hf_proper z)

/-- The coordinate proximal point of a closed proper convex function attains the infimum
in its quadratic Moreau envelope. -/
theorem coordinateProx_spec {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn Set.univ f) (z : Fin n → ℝ) :
    AttainsCoordinateMoreauEnvelopeAt f z (coordinateProx f hf_closed hf_proper z) :=
  Classical.choose_spec (exists_coordinateMoreauAttainer f hf_closed hf_proper z)

/-- The conjugate coordinate proximal point of a closed proper convex function attains the
infimum in the quadratic Moreau envelope of its Fenchel conjugate. -/
theorem conjugateCoordinateProx_spec {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn Set.univ f) (z : Fin n → ℝ) :
    AttainsCoordinateMoreauEnvelopeAt (fenchelConjugate f) z
      (conjugateCoordinateProx f hf_closed hf_proper z) :=
  Classical.choose_spec (exists_conjugateCoordinateMoreauAttainer f hf_closed hf_proper z)

/-- A pair with sum `z` whose second component satisfies the coordinate subgradient
inequality of `f` at the first. This inequality describes the subdifferential graph whenever
the effective domain is nonempty. -/
def IsCoordinateSubgradientDecomposition {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (z x xStar : Fin n → ℝ) : Prop :=
  z = x + xStar ∧ IsEuclideanSubgradientAt f x xStar

/-- For a closed proper convex function, the proximal point uniquely attains the quadratic Moreau
envelope, the conjugate proximal point is its residual, and this pair is the unique point of the
subdifferential graph with sum `z`. -/
theorem coordinateProx_decomposition {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    ∀ z : Fin n → ℝ,
      let x := coordinateProx (n := n) f hf_closed hf_proper z
      let xStar := z - x
      AttainsCoordinateMoreauEnvelopeAt f z x ∧
        (∃! x0 : Fin n → ℝ, AttainsCoordinateMoreauEnvelopeAt f z x0) ∧
        coordinateProx (n := n) (fenchelConjugate f)
          ⟨(fenchelConjugate_closedConvex (n := n) (f := f)).2,
            (fenchelConjugate_closedConvex (n := n) (f := f)).1⟩
          (proper_fenchelConjugate_of_proper (n := n) (f := f) hf_proper) z = z - x ∧
        IsCoordinateSubgradientDecomposition f z x xStar ∧
        (∃! p : (Fin n → ℝ) × (Fin n → ℝ), IsCoordinateSubgradientDecomposition f z p.1 p.2) := by
  intro z
  let hStarClosed : ERealFunction.ClosedConvexFunction (fenchelConjugate f) :=
    ⟨(fenchelConjugate_closedConvex (n := n) (f := f)).2,
      (fenchelConjugate_closedConvex (n := n) (f := f)).1⟩
  let hStarProper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
      (fenchelConjugate f) :=
    proper_fenchelConjugate_of_proper (n := n) (f := f) hf_proper
  let x := coordinateProx (n := n) f hf_closed hf_proper z
  let y := coordinateProx (n := n) (fenchelConjugate f) hStarClosed hStarProper z
  change AttainsCoordinateMoreauEnvelopeAt f z x ∧
    (∃! x0 : Fin n → ℝ, AttainsCoordinateMoreauEnvelopeAt f z x0) ∧
    y = z - x ∧ IsCoordinateSubgradientDecomposition f z x (z - x) ∧
    (∃! p : (Fin n → ℝ) × (Fin n → ℝ), IsCoordinateSubgradientDecomposition f z p.1 p.2)
  have hMoreau := coordinateMoreau_decomposition f hf_closed hf_proper z
  have hPrimalUnique :
      ∃! x0 : Fin n → ℝ, AttainsCoordinateMoreauEnvelopeAt f z x0 :=
    hMoreau.2.2.2.1
  have hDualUnique :
      ∃! xStar : Fin n → ℝ,
        AttainsCoordinateMoreauEnvelopeAt (fenchelConjugate f) z xStar :=
    hMoreau.2.2.2.2.1
  have hPair := hMoreau.2.2.2.2.2.1
  have hxAttains : AttainsCoordinateMoreauEnvelopeAt f z x :=
    coordinateProx_spec f hf_closed hf_proper z
  have hyAttains : AttainsCoordinateMoreauEnvelopeAt (fenchelConjugate f) z y :=
    coordinateProx_spec (fenchelConjugate f) hStarClosed hStarProper z
  have hGraphXY :
      z = x + y ∧ dotProductEquiv ℝ (Fin n) y ∈ subgradientInequalitySet f x :=
    (hPair x y).1 ⟨hxAttains, hyAttains⟩
  have hyEq : y = z - x := by
    rw [hGraphXY.1]
    abel
  have hGraphXSub : IsCoordinateSubgradientDecomposition f z x (z - x) := by
    simpa [IsCoordinateSubgradientDecomposition, IsEuclideanSubgradientAt, hyEq] using hGraphXY
  refine ⟨hxAttains, hPrimalUnique, hyEq, hGraphXSub, ?_⟩
  refine ⟨(x, z - x), hGraphXSub, ?_⟩
  intro p hp
  have hpAttains :
      AttainsCoordinateMoreauEnvelopeAt f z p.1 ∧
        AttainsCoordinateMoreauEnvelopeAt (fenchelConjugate f) z p.2 :=
    (hPair p.1 p.2).2 (by
      simpa [IsCoordinateSubgradientDecomposition, IsEuclideanSubgradientAt] using hp)
  apply Prod.ext
  · exact hPrimalUnique.unique hpAttains.1 hxAttains
  · exact (hDualUnique.unique hpAttains.2 hyAttains).trans hyEq

/-- The chosen dual minimizer in Moreau's decomposition is the complementary vector
`z - prox(z | f)`. -/
theorem conjugateCoordinateProx_eq_sub {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    ∀ z : Fin n → ℝ,
      conjugateCoordinateProx (n := n) f hf_closed hf_proper z =
        z - coordinateProx (n := n) f hf_closed hf_proper z := by
  intro z
  let hStarClosed : ERealFunction.ClosedConvexFunction (fenchelConjugate f) :=
    ⟨(fenchelConjugate_closedConvex (n := n) (f := f)).2,
      (fenchelConjugate_closedConvex (n := n) (f := f)).1⟩
  let hStarProper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
      (fenchelConjugate f) :=
    proper_fenchelConjugate_of_proper (n := n) (f := f) hf_proper
  let y := conjugateCoordinateProx (n := n) f hf_closed hf_proper z
  let y0 := coordinateProx (n := n) (fenchelConjugate f) hStarClosed hStarProper z
  have hDualUnique :
      ∃! xStar : Fin n → ℝ,
        AttainsCoordinateMoreauEnvelopeAt (fenchelConjugate f) z xStar :=
    (coordinateMoreau_decomposition f hf_closed hf_proper z).2.2.2.2.1
  have hyAttains : AttainsCoordinateMoreauEnvelopeAt (fenchelConjugate f) z y :=
    conjugateCoordinateProx_spec f hf_closed hf_proper z
  have hy0Attains : AttainsCoordinateMoreauEnvelopeAt (fenchelConjugate f) z y0 :=
    coordinateProx_spec (fenchelConjugate f) hStarClosed hStarProper z
  have hyEq : y = y0 := hDualUnique.unique hyAttains hy0Attains
  have hy0Eq : y0 = z - coordinateProx (n := n) f hf_closed hf_proper z := by
    simpa [y0, hStarClosed, hStarProper] using
      (coordinateProx_decomposition (n := n) f hf_closed hf_proper z).2.2.1
  exact hyEq.trans hy0Eq

/-- For a closed proper convex function `f`, the proximation operator of `f⋆` is the
complementary term in Moreau's decomposition. -/
theorem coordinateProx_fenchelConjugate_eq_sub {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    ∀ z : Fin n → ℝ,
      coordinateProx (n := n) (fenchelConjugate f)
        ⟨(fenchelConjugate_closedConvex (n := n) (f := f)).2,
          (fenchelConjugate_closedConvex (n := n) (f := f)).1⟩
        (proper_fenchelConjugate_of_proper (n := n) (f := f) hf_proper) z =
        z - coordinateProx (n := n) f hf_closed hf_proper z := by
  intro z
  exact (coordinateProx_decomposition (n := n) f hf_closed hf_proper z).2.2.1

/-- The coordinate proximal map of a closed proper convex function is nonexpansive in Euclidean
distance. -/
theorem coordinateProx_nonexpansive {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    ∀ z0 z1 : Fin n → ℝ,
      let d := coordinateProx f hf_closed hf_proper z1 - coordinateProx f hf_closed hf_proper z0
      Real.sqrt (dotProduct d d) ≤ Real.sqrt (dotProduct (z1 - z0) (z1 - z0)) := by
  intro z0 z1
  let x0 := coordinateProx (n := n) f hf_closed hf_proper z0
  let x1 := coordinateProx (n := n) f hf_closed hf_proper z1
  let y0 := z0 - x0
  let y1 := z1 - x1
  have hgraph0 : IsCoordinateSubgradientDecomposition f z0 x0 y0 := by
    simpa [x0, y0] using
      (coordinateProx_decomposition (n := n) f hf_closed hf_proper z0).2.2.2.1
  have hgraph1 : IsCoordinateSubgradientDecomposition f z1 x1 y1 := by
    simpa [x1, y1] using
      (coordinateProx_decomposition (n := n) f hf_closed hf_proper z1).2.2.2.1
  have hmono : 0 ≤ dotProduct (x1 - x0) (y1 - y0) :=
    coordinateSubdifferential_monotone f hf_proper hgraph0.2 hgraph1.2
  have hsum : z1 - z0 = (x1 - x0) + (y1 - y0) := by
    rw [hgraph0.1, hgraph1.1]
    abel
  have hsq :
      dotProduct (x1 - x0) (x1 - x0) ≤ dotProduct (z1 - z0) (z1 - z0) := by
    rw [hsum]
    simp only [dotProduct_add, add_dotProduct]
    rw [dotProduct_comm (y1 - y0) (x1 - x0)]
    nlinarith [dotProduct_self_nonneg (y1 - y0)]
  simpa [x0, x1] using Real.sqrt_le_sqrt hsq

/-- The proximal point and its residual satisfy the coordinate subgradient relation. -/
private lemma coordinateProxPair_mem_graph {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (z : Fin n → ℝ) :
    ((coordinateProx (n := n) f hf_closed hf_proper z,
        z - coordinateProx (n := n) f hf_closed hf_proper z) :
      (Fin n → ℝ) × (Fin n → ℝ)) ∈
      {p : (Fin n → ℝ) × (Fin n → ℝ) |
        IsEuclideanSubgradientAt f p.1 p.2} :=
  (coordinateProx_decomposition f hf_closed hf_proper z).2.2.2.1.2

/-- Each point of the coordinate subdifferential graph is the proximal point and residual of its
sum. -/
private lemma coordinateProxPair_eq_of_graphPoint {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    {x xStar : Fin n → ℝ}
    (hx : IsEuclideanSubgradientAt f x xStar) :
    let z := x + xStar
    (coordinateProx (n := n) f hf_closed hf_proper z,
      z - coordinateProx (n := n) f hf_closed hf_proper z) = (x, xStar) := by
  dsimp
  have huniq :=
    (coordinateProx_decomposition (n := n) f hf_closed hf_proper (x + xStar)).2.2.2.2
  have hcanon :
      IsCoordinateSubgradientDecomposition f (x + xStar)
        (coordinateProx (n := n) f hf_closed hf_proper (x + xStar))
        ((x + xStar) - coordinateProx (n := n) f hf_closed hf_proper (x + xStar)) := by
    exact (coordinateProx_decomposition (n := n) f hf_closed hf_proper (x + xStar)).2.2.2.1
  have hgraph : IsCoordinateSubgradientDecomposition f (x + xStar) x xStar := by
    exact ⟨rfl, hx⟩
  exact ExistsUnique.unique huniq hcanon hgraph

/-- The selected proximal map of a closed proper convex function is continuous on the coordinate
space. -/
lemma continuous_coordinateProx {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    Continuous (coordinateProx (n := n) f hf_closed hf_proper) := by
  -- Compare the ambient sup norm with the Euclidean norm used by the nonexpansive estimate.
  refine (LipschitzWith.of_dist_le_mul
    (K := ⟨Real.sqrt (n : ℝ), Real.sqrt_nonneg _⟩) ?_).continuous
  intro z0 z1
  calc
    dist (coordinateProx (n := n) f hf_closed hf_proper z0)
        (coordinateProx (n := n) f hf_closed hf_proper z1) =
        ‖coordinateProx (n := n) f hf_closed hf_proper z0 -
          coordinateProx (n := n) f hf_closed hf_proper z1‖ := by
          rw [dist_eq_norm]
    _ ≤ Real.sqrt (dotProduct
        (coordinateProx f hf_closed hf_proper z0 - coordinateProx f hf_closed hf_proper z1)
        (coordinateProx f hf_closed hf_proper z0 - coordinateProx f hf_closed hf_proper z1)) :=
      (supNorm_le_piEuclideanNorm_and_piEuclideanNorm_le_sqrt_n_mul_supNorm _).1
    _ ≤ Real.sqrt (dotProduct (z0 - z1) (z0 - z1)) :=
      coordinateProx_nonexpansive f hf_closed hf_proper z1 z0
    _ ≤ Real.sqrt (n : ℝ) * ‖z0 - z1‖ :=
      (supNorm_le_piEuclideanNorm_and_piEuclideanNorm_le_sqrt_n_mul_supNorm _).2
    _ = Real.sqrt (n : ℝ) * dist z0 z1 := by rw [dist_eq_norm]

/-- The pair consisting of a coordinate proximal point and its residual varies continuously with
the input. -/
private lemma continuous_coordinateProxPair {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    Continuous (fun z : Fin n → ℝ =>
      ((coordinateProx (n := n) f hf_closed hf_proper z,
        z - coordinateProx (n := n) f hf_closed hf_proper z) :
          (Fin n → ℝ) × (Fin n → ℝ))) := by
  refine
    (continuous_coordinateProx
      (n := n) f hf_closed hf_proper).prodMk
      (continuous_id.sub
        (continuous_coordinateProx
          (n := n) f hf_closed hf_proper))

/-- Addition is a homeomorphism from the coordinate subdifferential graph of a closed proper
convex function to the coordinate space. Its inverse uses the proximal point and its residual. -/
@[no_expose] noncomputable def subgradientGraphAddHomeomorph {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn Set.univ f) :
    {p : (Fin n → ℝ) × (Fin n → ℝ) | IsEuclideanSubgradientAt f p.1 p.2} ≃ₜ (Fin n → ℝ) where
  toEquiv :=
    { toFun := fun p => p.1.1 + p.1.2
      invFun := fun z =>
        ⟨(coordinateProx f hf_closed hf_proper z, z - coordinateProx f hf_closed hf_proper z),
          coordinateProxPair_mem_graph f hf_closed hf_proper z⟩
      left_inv := fun p =>
        Subtype.ext (coordinateProxPair_eq_of_graphPoint f hf_closed hf_proper p.2)
      right_inv := fun z => by simp }
  continuous_toFun := continuous_subtype_val.fst.add continuous_subtype_val.snd
  continuous_invFun := (continuous_coordinateProxPair f hf_closed hf_proper).subtype_mk
    (coordinateProxPair_mem_graph f hf_closed hf_proper)

/-- The coordinate subdifferential graph homeomorphism sends a pair to its sum. -/
@[simp] theorem subgradientGraphAddHomeomorph_apply {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn Set.univ f)
    (p : {p : (Fin n → ℝ) × (Fin n → ℝ) | IsEuclideanSubgradientAt f p.1 p.2}) :
    subgradientGraphAddHomeomorph f hf_closed hf_proper p = p.1.1 + p.1.2 := by
  unfold subgradientGraphAddHomeomorph
  rfl

/-- The inverse graph homeomorphism sends a vector to its proximal point and residual. -/
@[simp] theorem subgradientGraphAddHomeomorph_symm_apply_val {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn Set.univ f) (z : Fin n → ℝ) :
    ((subgradientGraphAddHomeomorph f hf_closed hf_proper).symm z).val =
      (coordinateProx f hf_closed hf_proper z, z - coordinateProx f hf_closed hf_proper z) := by
  unfold subgradientGraphAddHomeomorph
  rfl

/-- For a closed proper convex function, the coordinate subdifferential graph admits a
homeomorphism onto the coordinate space taking each graph point to the sum of its components. -/
theorem exists_subgradientGraphAddHomeomorph {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    ∃ h :
      {p : (Fin n → ℝ) × (Fin n → ℝ) |
        IsEuclideanSubgradientAt f p.1 p.2} ≃ₜ (Fin n → ℝ),
      ∀ p, h p = p.1.1 + p.1.2 :=
  ⟨subgradientGraphAddHomeomorph f hf_closed hf_proper,
    subgradientGraphAddHomeomorph_apply f hf_closed hf_proper⟩

/-- Every coordinate vector is the sum of a point and one of its subgradients for a closed
proper convex function. -/
theorem exists_coordinateSubgradient_sum {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn Set.univ f) (z : Fin n → ℝ) :
    ∃ x u : Fin n → ℝ, u ∈ {u | IsEuclideanSubgradientAt f x u} ∧ z = x + u := by
  let x := coordinateProx f hf_closed hf_proper z
  have h := (coordinateProx_decomposition f hf_closed hf_proper z).2.2.2.1
  exact ⟨x, z - x, h.2, h.1⟩

end ERealConvex

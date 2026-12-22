/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.CrossPolytope
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.Instances.Real.Lemmas
public import ReasLib.Analysis.Convex.StdSimplexFaces
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Convex.StandardSimplex

/-! # Faces and vertices of the cross-polytope and its simplex lift -/

@[expose] public section

open scoped BigOperators Matrix Pointwise

namespace CrossPolytope

/-- The coefficient vector of the signed subset inequality is `1` on `S` and `-1` elsewhere. -/
def signedNormal {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ :=
  fun i ↦ if i ∈ S then 1 else -1

/-- The signed subset sum is the dot product with `signedNormal S`. -/
theorem signedNormal_dotProduct {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) :
    signedNormal S ⬝ᵥ x = signed_coordinate_sum S x := by
  classical
  rw [dotProduct, signed_coordinate_sum]
  calc
    ∑ i : Fin n, signedNormal S i * x i
        = ∑ i : Fin n,
            ((if i ∈ S then x i else 0) + (if i ∈ Finset.univ \ S then -x i else 0)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            by_cases hiS : i ∈ S
            · simp [signedNormal, hiS]
            · simp [signedNormal, hiS]
    _ = S.sum (fun i ↦ x i) + (Finset.univ \ S).sum (fun i ↦ -x i) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem]
          simp
    _ = S.sum (fun i ↦ x i) - (Finset.univ \ S).sum fun i ↦ x i := by
          rw [sub_eq_add_neg, Finset.sum_neg_distrib]

end CrossPolytope

/-- The equality face of `octahedron n` cut out by the signed subset inequality indexed by `S`. -/
abbrev octahedron_signed_face (n : ℕ) (S : Finset (Fin n)) : Set (Fin n → ℝ) :=
  face_set (octahedron n) (CrossPolytope.signedNormal S) 1

/-- Membership in `octahedron_signed_face n S` means lying in `octahedron n` with the signed
subset inequality for `S` tight at equality. -/
theorem mem_octahedron_signed_face_iff {n : ℕ} {S : Finset (Fin n)} {x : Fin n → ℝ} :
    x ∈ octahedron_signed_face n S ↔ x ∈ octahedron n ∧ signed_coordinate_sum S x = 1 := by
  rw [mem_face_set_iff, ← CrossPolytope.signedNormal_dotProduct]

namespace CrossPolytope

/-- The signed unit vectors in `Fin n → ℝ`. For `0 < n`, this set equals the extreme
points of `octahedron n`. -/
def vertices (n : ℕ) : Set (Fin n → ℝ) :=
  Set.range (fun i : Fin n ↦ Pi.single i (1 : ℝ)) ∪
    Set.range (fun i : Fin n ↦ -Pi.single i (1 : ℝ))

/-- Membership in `vertices n` means being a positive or negative unit vector. -/
theorem mem_vertices_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ vertices n ↔
      (∃ i : Fin n, x = Pi.single i (1 : ℝ)) ∨
        ∃ i : Fin n, x = -Pi.single i (1 : ℝ) := by
  constructor
  · intro hx
    simpa [vertices, eq_comm] using hx
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> simp [vertices]

/-- The signed octahedron is convex. -/
theorem convex (n : ℕ) : Convex ℝ (octahedron n) := by
  -- The `ℓ¹` inequality is preserved under convex combinations by the triangle inequality.
  intro x hx y hy a b ha hb hab
  rw [mem_octahedron_iff] at hx hy ⊢
  calc
    ∑ i : Fin n, |(a • x + b • y) i|
        = ∑ i : Fin n, |a * x i + b * y i| := by
            simp [Pi.smul_apply]
    _ ≤ ∑ i : Fin n, (a * |x i| + b * |y i|) := by
          refine Finset.sum_le_sum ?_
          intro i hi
          calc
            |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
            _ = a * |x i| + b * |y i| := by
                  simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ = a * ∑ i : Fin n, |x i| + b * ∑ i : Fin n, |y i| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ a * 1 + b * 1 := by
          gcongr
    _ = 1 := by nlinarith

end CrossPolytope

/-- The unit vector at `i` is taken with positive sign when `i ∈ S` and negative sign otherwise. -/
def octahedron_signed_vertex {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : Fin n → ℝ :=
  if i ∈ S then Pi.single i (1 : ℝ) else -Pi.single i (1 : ℝ)

namespace CrossPolytope

/-- Each signed unit vector lies in the octahedron. -/
theorem signedVertex_mem {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    octahedron_signed_vertex S i ∈ octahedron n := by
  -- A signed unit vector has exactly one nonzero coordinate, so its `ℓ¹` norm is `1`.
  have hsingle : ∑ x : Fin n, |Pi.single i (1 : ℝ) x| = 1 := by
    calc
      ∑ x : Fin n, |Pi.single i (1 : ℝ) x|
          = ∑ x : Fin n, Pi.single i (1 : ℝ) x := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              by_cases hji : j = i
              · subst j
                simp
              · simp [hji]
      _ = 1 := by
            simp
  rw [mem_octahedron_iff, octahedron_signed_vertex]
  by_cases hiS : i ∈ S
  · simp [hiS, hsingle]
  · simp [hiS, hsingle]

/-- The signed inequality indexed by `S` is tight on each sign-compatible
vertex. -/
theorem signedSum_signedVertex {n : ℕ} (S : Finset (Fin n))
    (i : Fin n) :
    signed_coordinate_sum S (octahedron_signed_vertex S i) = 1 := by
  -- The sign-compatible unit vector contributes exactly one unit to the signed sum.
  rw [octahedron_signed_vertex]
  by_cases hiS : i ∈ S
  · simp [signed_coordinate_sum, hiS]
  · simp [signed_coordinate_sum, hiS]

end CrossPolytope

/-- Each sign-compatible signed unit vector belongs to the equality face
cut out by the corresponding signed inequality. -/
theorem octahedron_signed_vertex_mem_face {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    octahedron_signed_vertex S i ∈ octahedron_signed_face n S := by
  -- Membership in the equality face is exactly octahedron membership plus tightness of the
  -- supporting inequality.
  rw [mem_octahedron_signed_face_iff]
  exact ⟨CrossPolytope.signedVertex_mem S i,
    CrossPolytope.signedSum_signedVertex S i⟩

namespace CrossPolytope

/-- The signed face is convex. -/
theorem convex_signedFace (n : ℕ) (S : Finset (Fin n)) :
    Convex ℝ (octahedron_signed_face n S) := by
  -- Transport the equality through the signed dot product.
  intro x hx y hy a b ha hb hab
  rw [mem_octahedron_signed_face_iff] at hx hy ⊢
  refine ⟨convex n hx.1 hy.1 ha hb hab, ?_⟩
  calc
    signed_coordinate_sum S (a • x + b • y)
        = signedNormal S ⬝ᵥ (a • x + b • y) := by
            symm
            rw [signedNormal_dotProduct]
    _ = signedNormal S ⬝ᵥ (a • x) +
          signedNormal S ⬝ᵥ (b • y) := by
            rw [dotProduct_add]
    _ = a * (signedNormal S ⬝ᵥ x) +
          b * (signedNormal S ⬝ᵥ y) := by
            rw [dotProduct_smul, dotProduct_smul]
            simp [smul_eq_mul]
    _ = a * signed_coordinate_sum S x + b * signed_coordinate_sum S y := by
          rw [signedNormal_dotProduct, signedNormal_dotProduct]
    _ = 1 := by nlinarith [hx.2, hy.2, hab]

/-- The sign-compatible signed unit vectors are affinely independent. -/
theorem affineIndependent_signedVertex {n : ℕ} (S : Finset (Fin n)) :
    AffineIndependent ℝ (octahedron_signed_vertex S) := by
  -- The signed vertex family is the standard basis rescaled coordinatewise by the units `±1`.
  let w : Fin n → ℝˣ := fun i ↦ if i ∈ S then 1 else -1
  let basis : Fin n → Fin n → ℝ := fun i ↦ Pi.single i (1 : ℝ)
  have hEq : octahedron_signed_vertex S = w • basis := by
    funext i
    by_cases hiS : i ∈ S
    · simp [octahedron_signed_vertex, w, basis, hiS]
    · simp [octahedron_signed_vertex, w, basis, hiS]
  -- Turning linear independence into affine independence matches the ambient vector-space setting.
  simpa only [hEq] using
    (((Pi.linearIndependent_single_one (Fin n) ℝ).units_smul w).affineIndependent)

/-- On a signed equality face, the total slack in the inequality
`signed_coordinate_sum S x ≤ ∑ i, |x i|` vanishes. -/
theorem signedFace_defect_sum_eq_zero {n : ℕ} (S : Finset (Fin n))
    {x : Fin n → ℝ} (hx : x ∈ octahedron_signed_face n S) :
    ∑ i : Fin n, (if i ∈ S then |x i| - x i else |x i| + x i) = 0 := by
  rw [mem_octahedron_signed_face_iff] at hx
  have hsum_abs_eq_one : ∑ i : Fin n, |x i| = 1 := by
    -- Equality of the face inequality forces equality in the ambient `ℓ¹` bound as well.
    have hoct : ∑ i : Fin n, |x i| ≤ 1 := mem_octahedron_iff.mp hx.1
    have hsigned : signed_coordinate_sum S x ≤ ∑ i : Fin n, |x i| :=
      signed_coordinate_sum_le_sum_abs S x
    linarith
  -- Rewrite the defect sum as the gap `∑ |x i| - signed_coordinate_sum S x`.
  calc
    ∑ i : Fin n, (if i ∈ S then |x i| - x i else |x i| + x i)
        = ∑ i : Fin n, |x i| - signed_coordinate_sum S x := by
            rw [signed_coordinate_sum]
            calc
              ∑ i : Fin n, (if i ∈ S then |x i| - x i else |x i| + x i)
                  = ∑ i : Fin n, (|x i| + if i ∈ S then -x i else x i) := by
                      refine Finset.sum_congr rfl ?_
                      intro i hi
                      by_cases hiS : i ∈ S <;> simp [hiS, sub_eq_add_neg]
              _ = (∑ i : Fin n, |x i|) + ∑ i : Fin n, (if i ∈ S then -x i else x i) := by
                    rw [Finset.sum_add_distrib]
              _ = (∑ i : Fin n, |x i|) -
                    (S.sum (fun i ↦ x i) - (Finset.univ \ S).sum fun i ↦ x i) := by
                    congr 1
                    calc
                      ∑ i : Fin n, (if i ∈ S then -x i else x i)
                          = ∑ i : Fin n,
                              ((if i ∈ S then -x i else 0) +
                                (if i ∈ Finset.univ \ S then x i else 0)) := by
                                  refine Finset.sum_congr rfl ?_
                                  intro i hi
                                  by_cases hiS : i ∈ S <;> simp [hiS]
                      _ = S.sum (fun i ↦ -x i) + (Finset.univ \ S).sum (fun i ↦ x i) := by
                            rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem]
                            simp
                      _ = -(S.sum fun i ↦ x i) + (Finset.univ \ S).sum fun i ↦ x i := by
                            rw [Finset.sum_neg_distrib]
                      _ = -((S.sum fun i ↦ x i) - (Finset.univ \ S).sum fun i ↦ x i) := by
                            ring
    _ = 0 := by
          linarith [hsum_abs_eq_one, hx.2]

/-- Every point on the signed equality face is the convex combination
of the sign-compatible signed unit vectors with weights `|x i|`. -/
theorem signedFace_barycentric {n : ℕ} (S : Finset (Fin n))
    {x : Fin n → ℝ} (hx : x ∈ octahedron_signed_face n S) :
    (∑ i : Fin n, |x i| = 1) ∧ x = ∑ i : Fin n, |x i| • octahedron_signed_vertex S i := by
  rw [mem_octahedron_signed_face_iff] at hx
  have hsum_abs_eq_one : ∑ i : Fin n, |x i| = 1 := by
    -- The face equality saturates the octahedron bound.
    have hoct : ∑ i : Fin n, |x i| ≤ 1 := mem_octahedron_iff.mp hx.1
    have hsigned : signed_coordinate_sum S x ≤ ∑ i : Fin n, |x i| :=
      signed_coordinate_sum_le_sum_abs S x
    linarith
  have hdefect_zero := signedFace_defect_sum_eq_zero S (x := x) (by
    exact (mem_octahedron_signed_face_iff).2 hx)
  have hdefect_nonneg :
      ∀ i ∈ Finset.univ, 0 ≤ (if i ∈ S then |x i| - x i else |x i| + x i) := by
    intro i hi
    by_cases hiS : i ∈ S
    · simpa [hiS] using sub_nonneg.mpr (le_abs_self (x i))
    · have habs : -x i ≤ |x i| := neg_le_abs (x i)
      simp [hiS]
      linarith
  have hdefect_each :
      ∀ i : Fin n, (if i ∈ S then |x i| - x i else |x i| + x i) = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg hdefect_nonneg).mp hdefect_zero i (by simp)
  refine ⟨hsum_abs_eq_one, ?_⟩
  -- The coordinatewise defect equalities recover the sign pattern, so only the matching basis
  -- vector survives in each coordinate of the barycentric sum.
  ext j
  have hsum_apply :
      (∑ i : Fin n, |x i| • octahedron_signed_vertex S i) j =
        if j ∈ S then |x j| else -|x j| := by
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · by_cases hjS : j ∈ S <;> simp [octahedron_signed_vertex, hjS]
    · intro i hi hij
      by_cases hiS : i ∈ S <;> simp [octahedron_signed_vertex, hiS, hij]
    · intro hj
      exact (hj (by simp)).elim
  by_cases hjS : j ∈ S
  · have hjzero : |x j| - x j = 0 := by simpa [hjS] using hdefect_each j
    have hcoord : x j = |x j| := by linarith
    calc
      x j = |x j| := hcoord
      _ = (∑ i : Fin n, |x i| • octahedron_signed_vertex S i) j := by
            simp [hsum_apply, hjS]
  · have hjzero : |x j| + x j = 0 := by simpa [hjS] using hdefect_each j
    have hcoord : x j = -|x j| := by linarith
    calc
      x j = -|x j| := hcoord
      _ = (∑ i : Fin n, |x i| • octahedron_signed_vertex S i) j := by
            simp [hsum_apply, hjS]

/-- Equality in the signed inequality identifies the signed face with the
convex hull of the sign-compatible signed unit vectors. -/
theorem signedFace_eq_convexHull {n : ℕ} (S : Finset (Fin n)) :
    octahedron_signed_face n S = convexHull ℝ (Set.range (octahedron_signed_vertex S)) := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases signedFace_barycentric S hx with ⟨hsum_abs_eq_one, hrepr⟩
    -- The barycentric formula reconstructs every face point as a center of mass of the compatible
    -- signed vertices, which is automatically in their convex hull.
    have hcenter :
        Finset.univ.centerMass (fun i : Fin n ↦ |x i|) (octahedron_signed_vertex S) ∈
          convexHull ℝ (Set.range (octahedron_signed_vertex S)) := by
      refine Finset.univ.centerMass_mem_convexHull (fun i hi ↦ abs_nonneg (x i)) ?_ ?_
      · simp [hsum_abs_eq_one]
      · intro i hi
        exact ⟨i, rfl⟩
    have hcenter_eq :
        Finset.univ.centerMass (fun i : Fin n ↦ |x i|) (octahedron_signed_vertex S) =
          ∑ i : Fin n, |x i| • octahedron_signed_vertex S i := by
      simpa using
        (Finset.centerMass_eq_of_sum_1
          (t := Finset.univ) (w := fun i : Fin n ↦ |x i|) (z := octahedron_signed_vertex S)
          (by simpa using hsum_abs_eq_one))
    rw [hcenter_eq] at hcenter
    exact hrepr.symm ▸ hcenter
  · -- The reverse inclusion is immediate from convexity of the face and the fact that each
    -- sign-compatible signed unit vector lies on the face.
    refine convexHull_min ?_ (convex_signedFace n S)
    rintro _ ⟨i, rfl⟩
    exact octahedron_signed_vertex_mem_face S i

/-- The positive unit vector `e^i` lies in `octahedron n`. -/
theorem single_mem {n : ℕ} (i : Fin n) :
    Pi.single i (1 : ℝ) ∈ octahedron n := by
  -- This is the sign-compatible unit-vector case from the signed-face helper family.
  simpa [octahedron_signed_vertex] using
    (signedVertex_mem ({i} : Finset (Fin n)) i)

/-- The negative unit vector `-e^i` lies in `octahedron n`. -/
theorem neg_single_mem {n : ℕ} (i : Fin n) :
    -Pi.single i (1 : ℝ) ∈ octahedron n := by
  -- This is the opposite-sign unit-vector case from the same signed-vertex family.
  simpa [octahedron_signed_vertex] using
    (signedVertex_mem (∅ : Finset (Fin n)) i)

end CrossPolytope

namespace CrossPolytope.Lift

/-- The equality face of `octahedron_extension n` cut out by the coordinate inequality `z i ≥ 0`. -/
def coordinateFace (n : ℕ) (i : Fin (n + n)) :
    Set ((Fin n → ℝ) × (Fin (n + n) → ℝ)) :=
  {xz | xz ∈ octahedron_extension n ∧ xz.2 i = 0}

/-- Membership in `coordinateFace n i` means lying in the lifted
octahedron extension with `z i = 0`. -/
theorem mem_coordinateFace_iff
    {n : ℕ} {i : Fin (n + n)} {xz : (Fin n → ℝ) × (Fin (n + n) → ℝ)} :
    xz ∈ coordinateFace n i ↔
      xz ∈ octahedron_extension n ∧ xz.2 i = 0 := by
  rfl

/-- The positive block of the lifted variables as a linear map. -/
def posLinearMap (n : ℕ) :
    (Fin (n + n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.pi fun i : Fin n ↦
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + n) ↦ ℝ) (Fin.castAdd n i)

/-- The negative block of the lifted variables as a linear map. -/
def negLinearMap (n : ℕ) :
    (Fin (n + n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.pi fun i : Fin n ↦
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + n) ↦ ℝ) (Fin.natAdd n i)

/-- The graph embedding sends `z` to its positive block minus its negative block, paired
with `z`. Its image of the standard simplex is the lifted polyhedron. -/
def graphMap (n : ℕ) :
    (Fin (n + n) → ℝ) →ₗ[ℝ] ((Fin n → ℝ) × (Fin (n + n) → ℝ)) :=
  LinearMap.prod
    (posLinearMap n - negLinearMap n)
    LinearMap.id

/-- The graph vertices are the images of the simplex basis vertices. -/
def graphVertex (n : ℕ) (i : Fin (n + n)) :
    (Fin n → ℝ) × (Fin (n + n) → ℝ) :=
  graphMap n (Pi.single i (1 : ℝ))

/-- The graph map remembers the lifted coordinates, so it is injective. -/
theorem graphMap_injective (n : ℕ) :
    Function.Injective (graphMap n) := by
  -- The second component of the graph map is the identity on the lifted variables.
  intro z w hzw
  have hsnd := congrArg Prod.snd hzw
  simpa [graphMap] using hsnd

/-- The positive projection sends a positive-block basis vector to the
matching unit vector. -/
theorem posLinearMap_single_castAdd {n : ℕ} (j : Fin n) :
    posLinearMap n (Pi.single (Fin.castAdd n j) (1 : ℝ)) =
      Pi.single j (1 : ℝ) := by
  -- Only the `j`-th positive coordinate survives when we read a positive-block basis vector
  -- through the positive projection.
  ext k
  by_cases hkj : k = j
  · subst k
    simp [posLinearMap]
  · simp [posLinearMap, hkj]

/-- The negative projection kills a positive-block basis vector. -/
theorem negLinearMap_single_castAdd {n : ℕ} (j k : Fin n) :
    negLinearMap n (Pi.single (Fin.castAdd n j) (1 : ℝ)) k = 0 := by
  -- Positive-block and negative-block indices are disjoint inside `Fin (n + n)`.
  have hlt : Fin.castAdd n j < Fin.natAdd n k := by
    change (Fin.castAdd n j).1 < (Fin.natAdd n k).1
    simp [Fin.natAdd]
    omega
  have hneq : Fin.natAdd n k ≠ Fin.castAdd n j := by
    intro hEq
    exact (ne_of_lt hlt) hEq.symm
  have hneq' : ¬k.addNat n = Fin.castAdd n j := by
    simpa using hneq
  simpa [negLinearMap, Pi.single_apply] using
    (ite_eq_right hneq' : (if k.addNat n = Fin.castAdd n j then (1 : ℝ) else 0) = 0)

/-- The positive projection kills a negative-block basis vector. -/
theorem posLinearMap_single_natAdd {n : ℕ} (j k : Fin n) :
    posLinearMap n (Pi.single (Fin.natAdd n j) (1 : ℝ)) k = 0 := by
  -- The negative block lives strictly after the positive block in the lifted indexing.
  have hgt : Fin.castAdd n k < Fin.natAdd n j := by
    change (Fin.castAdd n k).1 < (Fin.natAdd n j).1
    simp [Fin.natAdd]
    omega
  have hneq : Fin.castAdd n k ≠ Fin.natAdd n j := ne_of_lt hgt
  have hneq' : ¬Fin.castAdd n k = j.addNat n := by
    simpa using hneq
  simpa [posLinearMap, Pi.single_apply] using
    (ite_eq_right hneq' : (if Fin.castAdd n k = j.addNat n then (1 : ℝ) else 0) = 0)

/-- The negative projection sends a negative-block basis vector to the
matching unit vector. -/
theorem negLinearMap_single_natAdd {n : ℕ} (j : Fin n) :
    negLinearMap n (Pi.single (Fin.natAdd n j) (1 : ℝ)) =
      Pi.single j (1 : ℝ) := by
  -- Only the `j`-th negative coordinate survives when we read a negative-block basis vector
  -- through the negative projection.
  ext k
  by_cases hkj : k = j
  · subst k
    simp [negLinearMap]
  · simp [negLinearMap, hkj]

/-- The first component of a graph vertex is the corresponding signed unit
vector. -/
theorem graphVertex_fst {n : ℕ} (i : Fin (n + n)) :
    Prod.fst (graphVertex n i) =
      match finSumFinEquiv.symm i with
      | Sum.inl j => Pi.single j (1 : ℝ)
      | Sum.inr j => -Pi.single j (1 : ℝ) := by
  -- Split the simplex basis index into the positive and negative blocks and compute the signed
  -- projection using the blockwise basis-vector formulas proved just above.
  cases h : finSumFinEquiv.symm i with
  | inl j =>
      have hi : i = Fin.castAdd n j := by
        simpa [h] using (finSumFinEquiv.apply_symm_apply i).symm
      subst i
      -- On the positive block, the graph map is `(+e^j, e^j)` and the first component is `e^j`.
      ext k
      have hpos :
          posLinearMap n (Pi.single (Fin.castAdd n j) (1 : ℝ)) k =
            (Pi.single j (1 : ℝ) : Fin n → ℝ) k := by
        simpa using congrArg (fun v : Fin n → ℝ ↦ v k)
          (posLinearMap_single_castAdd (n := n) j)
      have hneg :
          negLinearMap n (Pi.single (Fin.castAdd n j) (1 : ℝ)) k = 0 :=
        negLinearMap_single_castAdd (n := n) j k
      -- Evaluate the first component as the positive block minus the vanishing negative block.
      simp [graphVertex, graphMap,
        LinearMap.sub_apply, hpos, hneg]
  | inr j =>
      have hi : i = Fin.natAdd n j := by
        simpa [h] using (finSumFinEquiv.apply_symm_apply i).symm
      subst i
      -- On the negative block, the graph map is `(-e^j, e^{n+j})` and the first component is
      -- `-e^j`.
      ext k
      have hpos :
          posLinearMap n (Pi.single (Fin.natAdd n j) (1 : ℝ)) k = 0 :=
        posLinearMap_single_natAdd (n := n) j k
      have hneg :
          negLinearMap n (Pi.single (Fin.natAdd n j) (1 : ℝ)) k =
            (Pi.single j (1 : ℝ) : Fin n → ℝ) k := by
        simpa using congrArg (fun v : Fin n → ℝ ↦ v k)
          (negLinearMap_single_natAdd (n := n) j)
      -- Evaluate the first component as the zero positive block minus the negative unit vector.
      change
        posLinearMap n (Pi.single (Fin.natAdd n j) (1 : ℝ)) k -
            negLinearMap n (Pi.single (Fin.natAdd n j) (1 : ℝ)) k =
          -((Pi.single j (1 : ℝ) : Fin n → ℝ) k)
      rw [hpos, hneg]
      simp

/-- Projecting the graph vertices to the `x`-coordinates gives exactly
the signed unit vertices of the octahedron. -/
theorem image_fst_graphVertices {n : ℕ} :
    Prod.fst '' Set.range (graphVertex n) = CrossPolytope.vertices n := by
  -- The graph vertices split into the positive and negative simplex basis vectors, and the first
  -- component computation identifies those images with the signed unit vertices.
  ext x
  constructor
  · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
    rw [CrossPolytope.mem_vertices_iff]
    -- Read the first component via the graph-vertex block computation.
    simpa [graphVertex_fst] using
      (show
        ((∃ j : Fin n,
            Prod.fst (graphVertex n i) = Pi.single j (1 : ℝ)) ∨
          ∃ j : Fin n,
            Prod.fst (graphVertex n i) = -Pi.single j (1 : ℝ)) from by
          cases h : finSumFinEquiv.symm i with
          | inl j =>
              left
              exact ⟨j, by simpa [h] using
                (graphVertex_fst (n := n) i)⟩
          | inr j =>
              right
              exact ⟨j, by simpa [h] using
                (graphVertex_fst (n := n) i)⟩)
  · rw [CrossPolytope.mem_vertices_iff]
    rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · -- The positive unit vector is the first component of the positive-block graph vertex.
      refine ⟨graphVertex n (Fin.castAdd n j), ⟨Fin.castAdd n j, rfl⟩, ?_⟩
      have hsplit : finSumFinEquiv.symm (Fin.castAdd n j) = Sum.inl j := by
        exact finSumFinEquiv_symm_apply_castAdd (n := n) j
      have hfst :=
        graphVertex_fst (n := n) (Fin.castAdd n j)
      rw [hsplit] at hfst
      exact hfst
    · -- The negative unit vector is the first component of the negative-block graph vertex.
      refine ⟨graphVertex n (Fin.natAdd n j), ⟨Fin.natAdd n j, rfl⟩, ?_⟩
      have hsplit : finSumFinEquiv.symm (Fin.natAdd n j) = Sum.inr j := by
        simpa using (finSumFinEquiv_symm_apply_natAdd (m := n) (n := n) j)
      rw [graphVertex_fst (n := n) (Fin.natAdd n j), hsplit]

/-- The first component of each graph vertex is one of the signed unit
vertices of the octahedron. -/
theorem graphVertex_fst_mem_vertices {n : ℕ} (i : Fin (n + n)) :
    Prod.fst (graphVertex n i) ∈ CrossPolytope.vertices n := by
  -- The graph-vertex computation reduces membership to the positive or negative standard basis
  -- case according to the block containing `i`.
  rw [CrossPolytope.mem_vertices_iff]
  cases h : finSumFinEquiv.symm i with
  | inl j =>
      left
      exact ⟨j, by
        simpa [h] using graphVertex_fst (n := n) i⟩
  | inr j =>
      right
      exact ⟨j, by
        simpa [h] using graphVertex_fst (n := n) i⟩

/-- In positive dimension, each point of `octahedron n` is a convex combination of the first
components of the graph vertices of the lifted extension. -/
theorem exists_projected_weights {n : ℕ} (hn : 0 < n)
    {x : Fin n → ℝ} (hx : x ∈ octahedron n) :
    ∃ w : Fin (n + n) → ℝ,
      (∀ i, 0 ≤ w i) ∧
      (∑ i, w i = 1) ∧
      x = ∑ i, w i • Prod.fst (graphVertex n i) := by
  rcases exists_mem_octahedron_extension_of_sum_abs_le_one hn (mem_octahedron_iff.mp hx) with
    ⟨z, hz⟩
  rw [mem_octahedron_extension_iff] at hz
  rcases hz with ⟨hcoord, hsum, hz_pos, hz_neg⟩
  refine ⟨z, ?_, ?_, ?_⟩
  · -- Split the lifted coordinates into the positive and negative blocks to recover global
    -- nonnegativity of the barycentric weights.
    intro i
    cases h : finSumFinEquiv.symm i with
    | inl j =>
        have hi : i = Fin.castAdd n j := by
          simpa [h] using (finSumFinEquiv.apply_symm_apply i).symm
        rw [hi]
        simpa [octahedron_extension_pos] using hz_pos j
    | inr j =>
        have hi : i = Fin.natAdd n j := by
          simpa [h] using (finSumFinEquiv.apply_symm_apply i).symm
        rw [hi]
        simpa [octahedron_extension_neg] using hz_neg j
  · -- The extension normalization equation is exactly the simplex weight sum.
    rw [Fin.sum_univ_add]
    simpa [octahedron_extension_pos, octahedron_extension_neg, Finset.sum_add_distrib] using hsum
  · -- Expand the extension point through the graph linear map.
    have hgraph : graphMap n z = (x, z) := by
      ext
      · simp [graphMap, posLinearMap,
          negLinearMap, octahedron_extension_pos,
          octahedron_extension_neg, hcoord]
      · simp [graphMap]
    have hz_decomp : z = ∑ i : Fin (n + n), z i • Pi.single i (1 : ℝ) := by
      ext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j hj hij
        simp [hij]
      · intro hi
        exact (hi (by simp)).elim
    calc
      x = Prod.fst (graphMap n z) := by
            simpa using (congrArg Prod.fst hgraph).symm
      _ = Prod.fst
            (graphMap n
              (∑ i : Fin (n + n), z i • Pi.single i (1 : ℝ))) := by
            simpa using
              congrArg
                (fun w : Fin (n + n) → ℝ ↦ Prod.fst (graphMap n w))
                hz_decomp
      _ = ∑ i : Fin (n + n), z i • Prod.fst (graphVertex n i) := by
            change
              (LinearMap.fst ℝ (Fin n → ℝ) (Fin (n + n) → ℝ))
                  (graphMap n
                    (∑ i : Fin (n + n), z i • Pi.single i (1 : ℝ))) =
                ∑ i : Fin (n + n), z i • Prod.fst (graphVertex n i)
            simp [graphVertex, map_sum]

end CrossPolytope.Lift

/-- In positive dimension, the octahedron is the convex hull of its signed unit vertices. -/
theorem octahedron_eq_convexHull_vertices {n : ℕ} (hn : 0 < n) :
    octahedron n = convexHull ℝ (CrossPolytope.vertices n) := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases CrossPolytope.Lift.exists_projected_weights hn hx with ⟨w, hw_nonneg, hw_sum, hx_repr⟩
    -- The lifted extension witness gives a bona fide convex combination of signed vertices.
    have hcenter :
        Finset.univ.centerMass w (fun i : Fin (n + n) ↦
          Prod.fst (CrossPolytope.Lift.graphVertex n i)) ∈
            convexHull ℝ (CrossPolytope.vertices n) := by
      refine Finset.univ.centerMass_mem_convexHull (fun i hi ↦ hw_nonneg i) ?_ ?_
      · simp [hw_sum]
      · intro i hi
        exact CrossPolytope.Lift.graphVertex_fst_mem_vertices (n := n) i
    have hcenter_eq :
        Finset.univ.centerMass w
            (fun i : Fin (n + n) ↦ Prod.fst (CrossPolytope.Lift.graphVertex n i)) =
          ∑ i : Fin (n + n), w i • Prod.fst (CrossPolytope.Lift.graphVertex n i) := by
      simpa using
        (Finset.centerMass_eq_of_sum_1 (t := Finset.univ) (w := w)
          (z := fun i : Fin (n + n) ↦ Prod.fst (CrossPolytope.Lift.graphVertex n i)) hw_sum)
    rw [hcenter_eq] at hcenter
    exact hx_repr.symm ▸ hcenter
  · -- Every signed unit vertex already lies in `octahedron n`, so convexity gives the reverse
    -- inclusion immediately.
    refine convexHull_min ?_ (CrossPolytope.convex n)
    intro x hx
    rw [CrossPolytope.mem_vertices_iff] at hx
    rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact CrossPolytope.single_mem (n := n) i
    · exact CrossPolytope.neg_single_mem (n := n) i

namespace CrossPolytope

/-- For `0 < n`, the affine span of `octahedron n` has full dimension `n`. -/
theorem finrank_direction_affineSpan {n : ℕ} (_hn : 0 < n) :
    Module.finrank ℝ (affineSpan ℝ (octahedron n)).direction = n := by
  have hzero : (0 : Fin n → ℝ) ∈ octahedron n := by
    -- The origin satisfies the `ℓ¹` inequality with equality `0 ≤ 1`.
    rw [mem_octahedron_iff]
    simp
  have hbasis_le :
      Submodule.span ℝ (Set.range (fun i : Fin n ↦ (Pi.single i (1 : ℝ) : Fin n → ℝ))) ≤
        vectorSpan ℝ (octahedron n) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    -- Each positive unit vector lies in the octahedron, so its difference from the origin lies in
    -- the vector span of the octahedron.
    rw [vectorSpan_eq_span_vsub_set_right ℝ hzero]
    exact Submodule.subset_span ⟨Pi.single i (1 : ℝ), single_mem (n := n) i, by
      simp⟩
  have hbasis_top :
      Submodule.span ℝ (Set.range (fun i : Fin n ↦ (Pi.single i (1 : ℝ) : Fin n → ℝ))) = ⊤ := by
    -- The standard basis of `Fin n → ℝ` spans the whole ambient space.
    simpa using
      (Pi.linearIndependent_single_one (Fin n) ℝ).span_eq_top_of_card_eq_finrank'
        (by simp)
  have hvector_top : vectorSpan ℝ (octahedron n) = ⊤ := by
    -- The octahedron contains the standard basis, so its vector span is already the whole space.
    exact top_unique <| by
      rw [← hbasis_top]
      exact hbasis_le
  calc
    Module.finrank ℝ (affineSpan ℝ (octahedron n)).direction
        = Module.finrank ℝ (vectorSpan ℝ (octahedron n)) := by
            rw [direction_affineSpan]
    _ = Module.finrank ℝ (⊤ : Submodule ℝ (Fin n → ℝ)) := by rw [hvector_top]
    _ = n := by simp

end CrossPolytope

/-- For `0 < n`, every signed subset inequality defining `octahedron n` cuts out a facet. -/
theorem octahedron_signed_face_isFacetOf
    {n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) :
    IsFacetOf (octahedron n) (octahedron_signed_face n S) := by
  have h_nonempty : (octahedron_signed_face n S).Nonempty := by
    -- Any compatible signed unit vertex lies on the equality face.
    exact ⟨octahedron_signed_vertex S ⟨0, hn⟩, octahedron_signed_vertex_mem_face S ⟨0, hn⟩⟩
  have h_valid :
      is_valid_inequality (octahedron n) (CrossPolytope.signedNormal S) 1 := by
    -- The signed-face inequality is one of the defining octahedron inequalities.
    apply is_valid_inequality_iff.mpr
    intro x hx
    simpa [CrossPolytope.signedNormal_dotProduct] using
      (mem_octahedron_iff_forall_signed_coordinate_sum_le_one.mp hx) S
  have h_exposed : IsExposed ℝ (octahedron n) (octahedron_signed_face n S) := by
    -- Equality in a valid inequality always defines an exposed face.
    simpa [octahedron_signed_face] using
      isExposed_face_set_of_valid_inequality (P := octahedron n)
        (c := CrossPolytope.signedNormal S) (δ := 1) h_valid
  have h_face_dim :
      Module.finrank ℝ (affineSpan ℝ (octahedron_signed_face n S)).direction = n - 1 := by
    -- The face is the convex hull of `n` affinely independent signed unit vertices.
    rw [CrossPolytope.signedFace_eq_convexHull, affineSpan_convexHull,
      direction_affineSpan]
    exact (CrossPolytope.affineIndependent_signedVertex S).finrank_vectorSpan (n := n - 1) (by
      rw [Fintype.card_fin]
      omega)
  rw [isFacetOf_iff]
  refine ⟨h_nonempty, h_exposed, ?_⟩
  have hoct_dim := CrossPolytope.finrank_direction_affineSpan hn
  omega

namespace CrossPolytope

/-- The face cut out by `x i = 1` consists of the single positive unit
vector `e^i`. -/
theorem single_face_eq_singleton {n : ℕ} (i : Fin n) :
    face_set (octahedron n) (Pi.single i (1 : ℝ)) 1 = {Pi.single i (1 : ℝ)} := by
  ext x
  constructor
  · intro hx
    rw [mem_face_set_iff, mem_octahedron_iff] at hx
    have hxi : x i = 1 := by
      simpa using hx.2
    have hsum_eq : ∑ j : Fin n, |x j| = 1 := by
      have hsum_le : ∑ j : Fin n, |x j| ≤ 1 := hx.1
      have hi_le_sum :
          |x i| ≤ ∑ j : Fin n, |x j| := by
        exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (by simp)
      have habs_i : |x i| = 1 := by simp [hxi]
      linarith
    have hrest_eq_zero :
        Finset.sum (Finset.univ.erase i) (fun j : Fin n ↦ |x j|) = 0 := by
      rw [← Finset.sum_erase_add (s := Finset.univ) (a := i) (f := fun j : Fin n ↦ |x j|)
        (by simp)] at hsum_eq
      have habs_i : |x i| = 1 := by simp [hxi]
      linarith
    have hrest_nonneg :
        ∀ j ∈ Finset.univ.erase i, 0 ≤ |x j| := by
      intro j hj
      exact abs_nonneg (x j)
    have hzero : ∀ j : Fin n, j ≠ i → x j = 0 := by
      intro j hji
      have habs_zero :
          |x j| = 0 := by
        exact (Finset.sum_eq_zero_iff_of_nonneg hrest_nonneg).mp hrest_eq_zero j (by simp [hji])
      exact abs_eq_zero.mp habs_zero
    have hx_eq : x = Pi.single i (1 : ℝ) := by
      ext j
      by_cases hji : j = i
      · subst j
        simp [hxi]
      · simp [hji, hzero j hji]
    simp [hx_eq]
  · rintro rfl
    -- The positive unit vector lies in the octahedron and makes the supporting inequality tight.
    rw [mem_face_set_iff]
    refine ⟨single_mem (n := n) i, ?_⟩
    simp

/-- The face cut out by `-x i = 1` consists of the single negative unit
vector `-e^i`. -/
theorem neg_single_face_eq_singleton {n : ℕ} (i : Fin n) :
    face_set (octahedron n) (-Pi.single i (1 : ℝ)) 1 = {-Pi.single i (1 : ℝ)} := by
  ext x
  constructor
  · intro hx
    have hnegx : -x ∈ face_set (octahedron n) (Pi.single i (1 : ℝ)) 1 := by
      -- Negating the point turns the reflected supporting equation into the positive one.
      rw [mem_face_set_iff] at hx ⊢
      refine ⟨?_, ?_⟩
      · rw [mem_octahedron_iff] at hx ⊢
        simpa using hx.1
      · simpa [dotProduct] using hx.2
    have hsingle : -x ∈ ({Pi.single i (1 : ℝ)} : Set (Fin n → ℝ)) := by
      simpa [single_face_eq_singleton (n := n) i] using hnegx
    have hsingle_eq : -x = Pi.single i (1 : ℝ) := by
      simpa using hsingle
    have hx_eq : x = -Pi.single i (1 : ℝ) := by
      simpa using congrArg Neg.neg hsingle_eq
    simp [hx_eq]
  · rintro rfl
    -- The reflected unit vector is the negative of a positive singleton-face point.
    rw [mem_face_set_iff]
    refine ⟨neg_single_mem (n := n) i, ?_⟩
    rw [dotProduct, Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [hji]
    · intro hi
      exact (hi (by simp)).elim

/-- The positive unit vector `e^i` is an exposed, hence extreme, point of
`octahedron n`. -/
theorem single_mem_extremePoints {n : ℕ} (i : Fin n) :
    Pi.single i (1 : ℝ) ∈ (octahedron n).extremePoints ℝ := by
  -- The coordinate inequality `x i ≤ 1` is valid on `octahedron n`, and its equality face is the
  -- singleton `{e^i}`.
  have h_valid : is_valid_inequality (octahedron n) (Pi.single i (1 : ℝ)) 1 := by
    apply is_valid_inequality_iff.mpr
    intro x hx
    have hsum_le : ∑ j : Fin n, |x j| ≤ 1 := mem_octahedron_iff.mp hx
    calc
      (Pi.single i (1 : ℝ)) ⬝ᵥ x = x i := by simp
      _ ≤ |x i| := le_abs_self (x i)
      _ ≤ ∑ j : Fin n, |x j| := by
            exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (by simp)
      _ ≤ 1 := hsum_le
  have h_exposed :
      IsExposed ℝ (octahedron n) {Pi.single i (1 : ℝ)} := by
    -- Rewrite the equality face to the canonical singleton before converting exposed sets to
    -- exposed points.
    rw [← single_face_eq_singleton (n := n) i]
    exact isExposed_face_set_of_valid_inequality h_valid
  exact exposedPoints_subset_extremePoints <|
    (mem_exposedPoints_iff_exposed_singleton).2 h_exposed

/-- The negative unit vector `-e^i` is an exposed, hence extreme, point
of `octahedron n`. -/
theorem neg_single_mem_extremePoints {n : ℕ} (i : Fin n) :
    -Pi.single i (1 : ℝ) ∈ (octahedron n).extremePoints ℝ := by
  -- The reflected coordinate inequality `-x i ≤ 1` has the singleton face `{-e^i}`.
  have h_valid : is_valid_inequality (octahedron n) (-Pi.single i (1 : ℝ)) 1 := by
    apply is_valid_inequality_iff.mpr
    intro x hx
    have hsum_le : ∑ j : Fin n, |x j| ≤ 1 := mem_octahedron_iff.mp hx
    calc
      (-Pi.single i (1 : ℝ)) ⬝ᵥ x = -x i := by simp
      _ ≤ |x i| := by simpa using neg_le_abs (x i)
      _ ≤ ∑ j : Fin n, |x j| := by
            exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (by simp)
      _ ≤ 1 := hsum_le
  have h_exposed :
      IsExposed ℝ (octahedron n) {-Pi.single i (1 : ℝ)} := by
    -- Rewrite the equality face to the canonical singleton before applying the exposed-point API.
    rw [← neg_single_face_eq_singleton (n := n) i]
    exact isExposed_face_set_of_valid_inequality h_valid
  exact exposedPoints_subset_extremePoints <|
    (mem_exposedPoints_iff_exposed_singleton).2 h_exposed

/-- Every signed unit vertex of the octahedron is an extreme point. -/
theorem vertex_mem_extremePoints {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ vertices n) :
    x ∈ (octahedron n).extremePoints ℝ := by
  -- Split the signed vertex into the positive and negative basis-vector cases.
  rw [mem_vertices_iff] at hx
  rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact single_mem_extremePoints (n := n) i
  · exact neg_single_mem_extremePoints (n := n) i

/-- For `0 < n`, the extreme points of `octahedron n` are exactly the signed unit vectors
`± e^i`. -/
theorem extremePoints_eq_vertices
    {n : ℕ} (hn : 0 < n) :
    (octahedron n).extremePoints ℝ = vertices n := by
  apply Set.Subset.antisymm
  · intro x hx
    -- After rewriting the octahedron as a convex hull of its vertices, extreme points can only be
    -- those vertices.
    rw [octahedron_eq_convexHull_vertices hn] at hx
    exact extremePoints_convexHull_subset hx
  · intro x hx
    exact vertex_mem_extremePoints hx

/-- For `0 < n`, `octahedron n` has exactly `2n` extreme points. -/
theorem ncard_extremePoints
    {n : ℕ} (hn : 0 < n) :
    ((octahedron n).extremePoints ℝ).ncard = n + n := by
  rw [extremePoints_eq_vertices hn, vertices]
  have hpos_inj :
      Function.Injective (fun i : Fin n ↦ (Pi.single i (1 : ℝ) : Fin n → ℝ)) := by
    intro i j hij
    have hcoord := congrArg (fun f : Fin n → ℝ ↦ f i) hij
    by_cases hji : j = i
    · exact hji.symm
    · simp [hji] at hcoord
  have hneg_inj :
      Function.Injective (fun i : Fin n ↦ (-Pi.single i (1 : ℝ) : Fin n → ℝ)) := by
    intro i j hij
    exact hpos_inj <| by simpa using neg_injective hij
  have hdisj :
      Disjoint
        (Set.range (fun i : Fin n ↦ (Pi.single i (1 : ℝ) : Fin n → ℝ)))
        (Set.range (fun i : Fin n ↦ (-Pi.single i (1 : ℝ) : Fin n → ℝ))) := by
    refine Set.disjoint_left.2 ?_
    intro x hxpos hxneg
    rcases hxpos with ⟨i, rfl⟩
    rcases hxneg with ⟨j, hj⟩
    have hcoord := congrArg (fun f : Fin n → ℝ ↦ f i) hj
    by_cases hji : j = i
    · subst j
      norm_num at hcoord
    · simp [hji] at hcoord
  rw [Set.ncard_union_eq hdisj, Set.ncard_range_of_injective hpos_inj,
    Set.ncard_range_of_injective hneg_inj]
  simp

end CrossPolytope

namespace CrossPolytope.Lift

/-- The lifted octahedron extension is convex. -/
theorem convex (n : ℕ) :
    Convex ℝ (octahedron_extension n) := by
  intro x hx y hy a b ha hb hab
  rcases x with ⟨x₁, z₁⟩
  rcases y with ⟨x₂, z₂⟩
  rw [mem_octahedron_extension_iff] at hx hy ⊢
  rcases hx with ⟨hxcoord, hxsum, hxpos, hxneg⟩
  rcases hy with ⟨hycoord, hysum, hypos, hyneg⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- The defining relation `x = z⁺ - z⁻` is preserved coordinatewise by convex combinations.
    ext i
    have hx_i := congrArg (fun v : Fin n → ℝ ↦ v i) hxcoord
    have hy_i := congrArg (fun v : Fin n → ℝ ↦ v i) hycoord
    simp [octahedron_extension_pos, octahedron_extension_neg, Pi.smul_apply,
      hx_i, hy_i, sub_eq_add_neg, mul_add, add_comm, add_left_comm, add_assoc]
  · -- The normalization equation is linear in the lifted variables.
    calc
      ∑ i : Fin n,
          (octahedron_extension_pos (a • z₁ + b • z₂) i +
            octahedron_extension_neg (a • z₁ + b • z₂) i)
          = a * ∑ i : Fin n,
              (octahedron_extension_pos z₁ i + octahedron_extension_neg z₁ i) +
            b * ∑ i : Fin n,
              (octahedron_extension_pos z₂ i + octahedron_extension_neg z₂ i) := by
                simp [octahedron_extension_pos, octahedron_extension_neg, Pi.smul_apply,
                  Finset.sum_add_distrib, Finset.mul_sum, mul_add, add_assoc,
                  add_left_comm, add_comm]
      _ = 1 := by nlinarith [hxsum, hysum, hab]
  · -- Nonnegativity of the positive block is preserved under convex combinations with
    -- nonnegative coefficients.
    intro i
    have hnonneg :=
      add_nonneg (mul_nonneg ha (hxpos i)) (mul_nonneg hb (hypos i))
    simpa [octahedron_extension_pos, Pi.smul_apply, mul_add, add_mul] using hnonneg
  · -- The same holds for the negative block.
    intro i
    have hnonneg :=
      add_nonneg (mul_nonneg ha (hxneg i)) (mul_nonneg hb (hyneg i))
    simpa [octahedron_extension_neg, Pi.smul_apply, mul_add, add_mul] using hnonneg

/-- Every coordinate index has a different companion index because the
lifted variable set has cardinality `2n ≥ 2`. -/
theorem exists_other_index {n : ℕ} (i : Fin (n + n)) :
    ∃ j : Fin (n + n), j ≠ i := by
  -- The set of lifted coordinates cannot be a singleton because its cardinality is even.
  have hpos : 0 < n + n := by
    refine Nat.pos_of_ne_zero ?_
    intro h
    simpa [h] using i.isLt
  have htwo : 1 < n + n := by omega
  by_cases hi0 : i.1 = 0
  · refine ⟨⟨1, htwo⟩, ?_⟩
    intro h
    have : (1 : ℕ) = 0 := by simpa [hi0] using congrArg Fin.val h.symm
    omega
  · refine ⟨⟨0, hpos⟩, ?_⟩
    intro h
    exact hi0 (by simpa using congrArg Fin.val h.symm)

/-- The lifted polyhedron is the graph image of the standard simplex on
`Fin (n + n)`. -/
theorem eq_graphImage_stdSimplex {n : ℕ} :
    octahedron_extension n =
      graphMap n '' standardSimplex ℝ (Fin (n + n)) := by
  ext xz
  constructor
  · intro hxz
    rcases xz with ⟨x, z⟩
    rw [mem_octahedron_extension_iff] at hxz
    rcases hxz with ⟨hx, hsum, hz_pos, hz_neg⟩
    refine ⟨z, ?_, ?_⟩
    · -- Every lifted feasible point has nonnegative coordinates summing to one.
      refine ⟨?_, ?_⟩
      · intro j
        cases h : finSumFinEquiv.symm j with
        | inl i =>
            have hj : Fin.castAdd n i = j := by
              simpa [h] using (finSumFinEquiv.apply_symm_apply j)
            rw [← hj]
            simpa [octahedron_extension_pos] using hz_pos i
        | inr i =>
            have hj : Fin.natAdd n i = j := by
              simpa [h] using (finSumFinEquiv.apply_symm_apply j)
            rw [← hj]
            simpa [octahedron_extension_neg] using hz_neg i
      · -- The simplex normalization is exactly the extension's sum equation.
        rw [Fin.sum_univ_add]
        simpa [octahedron_extension_pos, octahedron_extension_neg,
          Finset.sum_add_distrib] using hsum
    · -- The graph map reconstructs the original lifted point.
      ext
      · simp [graphMap, posLinearMap,
          negLinearMap, octahedron_extension_pos,
          octahedron_extension_neg, hx]
      · simp [graphMap]
  · rintro ⟨z, hz, rfl⟩
    rw [mem_octahedron_extension_iff]
    have hz_nonneg : ∀ i : Fin (n + n), 0 ≤ z i := hz.1
    have hsum : ∑ i : Fin (n + n), z i = 1 := hz.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- The first graph component is the signed projection of `z`.
      ext i
      simp [graphMap, posLinearMap,
        negLinearMap, octahedron_extension_pos,
        octahedron_extension_neg]
    · -- Splitting the total simplex sum recovers the extension normalization equation.
      rw [Fin.sum_univ_add] at hsum
      rw [Finset.sum_add_distrib]
      simpa [graphMap, posLinearMap,
        negLinearMap, octahedron_extension_pos,
        octahedron_extension_neg] using hsum
    · intro i
      simpa [graphMap, octahedron_extension_pos] using hz_nonneg (Fin.castAdd n i)
    · intro i
      simpa [graphMap, octahedron_extension_neg] using hz_nonneg (Fin.natAdd n i)

/-- Every graph vertex whose index is not `i` belongs to the coordinate
face `z i = 0`. -/
theorem graphVertex_mem_coordinateFace {n : ℕ}
    (i : Fin (n + n)) (j : {j : Fin (n + n) // j ≠ i}) :
    graphVertex n j.1 ∈ coordinateFace n i := by
  -- A graph vertex comes from a simplex basis vertex, and omitting `i` forces the `i`-th lifted
  -- coordinate to vanish.
  rw [mem_coordinateFace_iff]
  refine ⟨?_, ?_⟩
  · rw [eq_graphImage_stdSimplex]
    exact ⟨Pi.single j.1 (1 : ℝ), single_mem_standardSimplex ℝ j.1, rfl⟩
  · simp [graphVertex, graphMap, j.2]

/-- The extension coordinate face is exactly the graph image of the
simplex coordinate face omitting the same lifted coordinate. -/
theorem coordinateFace_eq_graphImage
    {n : ℕ} (i : Fin (n + n)) :
    coordinateFace n i =
      graphMap n ''
        {z : Fin (n + n) → ℝ | z ∈ standardSimplex ℝ (Fin (n + n)) ∧ z i = 0} := by
  -- Transport the coordinate face through the graph map.
  ext xz
  constructor
  · intro hxz
    rw [mem_coordinateFace_iff] at hxz
    rcases hxz with ⟨hxz_ext, hxz_zero⟩
    rw [eq_graphImage_stdSimplex] at hxz_ext
    rcases hxz_ext with ⟨z, hz_simplex, rfl⟩
    refine ⟨z, ?_, rfl⟩
    -- The second component of the graph map is the identity, so the face equation
    -- becomes `z i = 0`.
    refine ⟨hz_simplex, ?_⟩
    simpa [graphMap] using hxz_zero
  · rintro ⟨z, hz, rfl⟩
    rw [mem_coordinateFace_iff]
    refine ⟨?_, ?_⟩
    · -- Any simplex point maps into the graph description of the extension.
      rw [eq_graphImage_stdSimplex]
      exact ⟨z, hz.1, rfl⟩
    · -- The graph map preserves the lifted coordinates in its second component.
      simpa [graphMap] using hz.2

/-- The coordinate face `z i = 0` is the convex hull of the graph
vertices omitting index `i`. -/
theorem coordinateFace_eq_convexHull
    {n : ℕ} (i : Fin (n + n)) :
    coordinateFace n i =
      convexHull ℝ
        (Set.range
          (fun j : {j : Fin (n + n) // j ≠ i} ↦ graphVertex n j.1)) := by
  -- Transport the omitted-coordinate simplex face through the graph map and identify the basis
  -- images with the omitted graph vertices.
  rw [coordinateFace_eq_graphImage]
  rw [StdSimplex.coordinateFace_eq_convexHull]
  rw [LinearMap.image_convexHull]
  congr 1
  ext xz
  constructor
  · rintro ⟨z, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Pi.single j.1 (1 : ℝ), ⟨j, rfl⟩, rfl⟩

/-- `octahedron_extension n` is the convex hull of its graph vertices. -/
theorem eq_convexHull_graphVertices {n : ℕ} :
    octahedron_extension n =
      convexHull ℝ (Set.range (graphVertex n)) := by
  -- Replace the simplex by the convex hull of its basis vertices, then push forward through the
  -- graph linear map.
  rw [eq_graphImage_stdSimplex]
  rw [← convexHull_range_single_eq_standardSimplex (R := ℝ) (ι := Fin (n + n))]
  rw [LinearMap.image_convexHull]
  congr 1
  ext p
  constructor
  · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Pi.single i (1 : ℝ), ⟨i, rfl⟩, rfl⟩

/-- The graph vertices inherit affine independence from the simplex
basis vertices. -/
theorem affineIndependent_graphVertex {n : ℕ} [NeZero n] :
    AffineIndependent ℝ (graphVertex n) := by
  -- The standard basis vectors are linearly independent, and the injective graph map preserves
  -- affine independence.
  simpa [graphVertex] using!
    ((Pi.linearIndependent_single_one (Fin (n + n)) ℝ).affineIndependent).map'
      (graphMap n).toAffineMap
      (graphMap_injective n)

/-- Omitting one graph vertex preserves affine independence. -/
theorem affineIndependent_omitted {n : ℕ}
    [NeZero n] (i : Fin (n + n)) :
    AffineIndependent ℝ
      (fun j : {j : Fin (n + n) // j ≠ i} ↦ graphVertex n j.1) := by
  -- This is the omitted-coordinate subfamily of the already affine-independent graph vertices.
  simpa using!
    (affineIndependent_graphVertex (n := n)).subtype
      {j : Fin (n + n) | j ≠ i}

/-- Every lifted coordinate of a feasible extension point is nonnegative. -/
theorem coordinate_nonneg {n : ℕ} (i : Fin (n + n))
    {xz : (Fin n → ℝ) × (Fin (n + n) → ℝ)} (hxz : xz ∈ octahedron_extension n) :
    0 ≤ xz.2 i := by
  rcases xz with ⟨x, z⟩
  rw [mem_octahedron_extension_iff] at hxz
  rcases hxz with ⟨hx, hsum, hz_pos, hz_neg⟩
  cases h : finSumFinEquiv.symm i with
  | inl j =>
      have hi : i = Fin.castAdd n j := by
        simpa [h] using (finSumFinEquiv.apply_symm_apply i).symm
      rw [hi]
      simpa [octahedron_extension_pos] using hz_pos j
  | inr j =>
      have hi : i = Fin.natAdd n j := by
        simpa [h] using (finSumFinEquiv.apply_symm_apply i).symm
      rw [hi]
      simpa [octahedron_extension_neg] using hz_neg j

/-- For `0 < n`, the affine span of the graph vertices has dimension `2n - 1`. -/
theorem finrank_graphVertices {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ
      (vectorSpan ℝ (Set.range (graphVertex n))) = n + n - 1 := by
  -- Affine independence of the graph vertices gives their dimension from their cardinality.
  exact (@affineIndependent_graphVertex n ⟨Nat.ne_of_gt hn⟩).finrank_vectorSpan (by
    rw [Fintype.card_fin]
    omega)

/-- The lifted polyhedron `octahedron_extension n` has affine dimension
`2n - 1`, measured in the natural-number `finrank` convention. -/
theorem finrank_direction_affineSpan
    {n : ℕ} :
    Module.finrank ℝ (affineSpan ℝ (octahedron_extension n)).direction = n + n - 1 := by
  by_cases hn : n = 0
  · -- In the degenerate case there are no lifted coordinates, so the extension is empty.
    subst hn
    have h_empty : octahedron_extension 0 = ∅ := by
      ext xz
      simp [octahedron_extension]
    rw [h_empty, AffineSubspace.span_empty]
    simp
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    -- The graph-simplex description reduces the affine span to the span of the graph vertices.
    rw [eq_convexHull_graphVertices, affineSpan_convexHull,
      direction_affineSpan]
    exact finrank_graphVertices hpos

/-- For each coordinate `i`, the inequality `z i ≥ 0` cuts out a facet
of the lifted polyhedron `octahedron_extension n`. -/
theorem coordinateFace_isFacetOf
    {n : ℕ} (i : Fin (n + n)) :
    IsFacetOf (octahedron_extension n) (coordinateFace n i) := by
  have hn_ne : n ≠ 0 := by
    intro hn
    subst hn
    exact Nat.not_lt_zero _ i.isLt
  have h_nonempty : (coordinateFace n i).Nonempty := by
    -- Any graph vertex other than the omitted one lies on the coordinate face `z i = 0`.
    rcases exists_other_index (n := n) i with ⟨j, hj⟩
    exact ⟨graphVertex n j,
      graphVertex_mem_coordinateFace (n := n) i ⟨j, hj⟩⟩
  let l :
      StrongDual ℝ ((Fin n → ℝ) × (Fin (n + n) → ℝ)) :=
    -((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin (n + n) → ℝ)))
  have h_exposed_eq :
      coordinateFace n i = l.toExposed (octahedron_extension n) := by
    ext xz
    constructor
    · intro hx
      rw [mem_coordinateFace_iff] at hx
      refine ⟨hx.1, ?_⟩
      intro yz hyz
      have hy_nonneg : 0 ≤ yz.2 i := coordinate_nonneg (n := n) i hyz
      simp [l, hx.2, hy_nonneg]
    · intro hx
      obtain ⟨yz, hyz⟩ := h_nonempty
      rw [mem_coordinateFace_iff] at hyz
      have hy_le : l yz ≤ l xz := hx.2 yz hyz.1
      have hx_nonneg : 0 ≤ xz.2 i := coordinate_nonneg (n := n) i hx.1
      have hl_nonneg : 0 ≤ l xz := by
        simpa [l, hyz.2] using hy_le
      have hl_nonpos : l xz ≤ 0 := by
        simpa [l] using neg_nonpos.mpr hx_nonneg
      have hl_eq : l xz = 0 := le_antisymm hl_nonpos hl_nonneg
      have hcoord : xz.2 i = 0 := by
        simp [l] at hl_eq
        linarith
      exact (mem_coordinateFace_iff).2 ⟨hx.1, hcoord⟩
  have h_exposed :
      IsExposed ℝ (octahedron_extension n) (coordinateFace n i) := by
    rw [h_exposed_eq]
    exact ContinuousLinearMap.toExposed.isExposed
  have h_face_dim :
      Module.finrank ℝ
          (affineSpan ℝ (coordinateFace n i)).direction =
        n + n - 2 := by
    -- The coordinate face is the convex hull of the omitted graph vertices, which still form an
    -- affine-independent family of size `2n - 1`.
    rw [coordinateFace_eq_convexHull,
      affineSpan_convexHull, direction_affineSpan]
    classical
    have hcard : Fintype.card {j : Fin (n + n) // j ≠ i} = n + n - 1 := by
      rw [Fintype.card_subtype_compl (fun j : Fin (n + n) ↦ j = i)]
      simp
    have hpos : 0 < n + n := Nat.zero_lt_of_lt i.isLt
    exact (@affineIndependent_omitted n ⟨hn_ne⟩ i).finrank_vectorSpan (by
      omega)
  rw [isFacetOf_iff]
  refine ⟨h_nonempty, h_exposed, ?_⟩
  have hdim := finrank_direction_affineSpan (n := n)
  omega

/-- The injective graph map preserves affine-span dimension on image
sets. -/
theorem finrank_affineSpan_graphImage
    {n : ℕ} {s : Set (Fin (n + n) → ℝ)} :
    Module.finrank ℝ
        (affineSpan ℝ (graphMap n '' s)).direction =
      Module.finrank ℝ (affineSpan ℝ s).direction := by
  let G := graphMap n
  let Gaff : (Fin (n + n) → ℝ) →ᵃ[ℝ] ((Fin n → ℝ) × (Fin (n + n) → ℝ)) := G.toAffineMap
  have hmap :
      affineSpan ℝ (G '' s) = AffineSubspace.map Gaff (affineSpan ℝ s) := by
    symm
    simpa [G, Gaff] using (AffineSubspace.map_span Gaff s)
  rw [hmap, AffineSubspace.map_direction, show Gaff.linear = G from LinearMap.toAffineMap_linear G]
  let e :
      (affineSpan ℝ s).direction ≃ₗ[ℝ]
        Submodule.map G (affineSpan ℝ s).direction :=
    Submodule.equivMapOfInjective G (graphMap_injective n)
      (affineSpan ℝ s).direction
  exact (LinearEquiv.finrank_eq e).symm

/-- The facets of `octahedron_extension n` are exactly the coordinate faces `z i = 0`
cut out by the inequalities `z i ≥ 0`. -/
theorem facets_eq_range
    {n : ℕ} :
    {F : Set ((Fin n → ℝ) × (Fin (n + n) → ℝ)) | IsFacetOf (octahedron_extension n) F} =
      Set.range (fun i : Fin (n + n) ↦ coordinateFace n i) := by
  classical
  by_cases hn : n = 0
  · subst hn
    have h_empty : octahedron_extension 0 = ∅ := by
      ext xz
      simp [octahedron_extension]
    ext F
    constructor
    · intro hF
      have hF' := isFacetOf_iff.mp hF
      have hsubset : F ⊆ octahedron_extension 0 := hF'.2.1.subset
      rcases hF'.1 with ⟨xz, hxz⟩
      have hxz_ext : xz ∈ octahedron_extension 0 := hsubset hxz
      exfalso
      simp [h_empty] at hxz_ext
    · intro hF
      rcases hF with ⟨i, _⟩
      exact Fin.elim0 i
  · ext F
    constructor
    · intro hF
      have hF' := isFacetOf_iff.mp hF
      obtain ⟨l, hF_eq⟩ := hF'.2.1 hF'.1
      let G := graphMap n
      let Fz : Set (Fin (n + n) → ℝ) :=
        {z | z ∈ standardSimplex ℝ (Fin (n + n)) ∧
          ∀ w ∈ standardSimplex ℝ (Fin (n + n)), l (G w) ≤ l (G z)}
      have hF_image : F = G '' Fz := by
        ext xz
        constructor
        · intro hxz
          rw [hF_eq] at hxz
          rw [eq_graphImage_stdSimplex] at hxz
          rcases hxz.1 with ⟨z, hz, rfl⟩
          refine ⟨z, ?_, rfl⟩
          refine ⟨hz, ?_⟩
          intro w hw
          have hGw : G w ∈ G '' standardSimplex ℝ (Fin (n + n)) := by
            exact ⟨w, hw, rfl⟩
          exact hxz.2 (G w) hGw
        · rintro ⟨z, hz, rfl⟩
          rw [hF_eq]
          refine ⟨?_, ?_⟩
          · rw [eq_graphImage_stdSimplex]
            exact ⟨z, hz.1, rfl⟩
          · intro yz hyz
            rw [eq_graphImage_stdSimplex] at hyz
            rcases hyz with ⟨w, hw, rfl⟩
            exact hz.2 w hw
      have hFz_nonempty : Fz.Nonempty := by
        rcases hF'.1 with ⟨xz, hxz⟩
        rw [hF_image] at hxz
        rcases hxz with ⟨z, hz, rfl⟩
        exact ⟨z, hz⟩
      let Gclm : (Fin (n + n) → ℝ) →L[ℝ] ((Fin n → ℝ) × (Fin (n + n) → ℝ)) :=
        G.toContinuousLinearMap
      have hFz_exposed :
          IsExposed ℝ (standardSimplex ℝ (Fin (n + n))) Fz := by
        change IsExposed ℝ (standardSimplex ℝ (Fin (n + n)))
          ((l.comp Gclm).toExposed (standardSimplex ℝ (Fin (n + n))))
        exact ContinuousLinearMap.toExposed.isExposed
      have hFz_dim :
          Module.finrank ℝ (affineSpan ℝ Fz).direction + 1 =
            Module.finrank ℝ (affineSpan ℝ (standardSimplex ℝ (Fin (n + n)))).direction := by
        have hdim := hF'.2.2
        rw [hF_image, eq_graphImage_stdSimplex,
          finrank_affineSpan_graphImage (n := n) (s := Fz),
          finrank_affineSpan_graphImage (n := n)
            (s := standardSimplex ℝ (Fin (n + n)))] at hdim
        exact hdim
      have hFz_facet :
          IsFacetOf (standardSimplex ℝ (Fin (n + n))) Fz := by
        exact isFacetOf_iff.mpr ⟨hFz_nonempty, hFz_exposed, hFz_dim⟩
      have hnn : 0 < n + n := by omega
      rcases StdSimplex.facet_eq_coordinateFace (m := n + n) hnn hFz_facet with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      symm
      calc
        F = G '' Fz := hF_image
        _ = G '' {z : Fin (n + n) → ℝ | z ∈ standardSimplex ℝ (Fin (n + n)) ∧ z i = 0} := by
              rw [hi]
        _ = coordinateFace n i := by
              simpa [G] using
                (coordinateFace_eq_graphImage
                  (n := n) i).symm
    · rintro ⟨i, rfl⟩
      exact coordinateFace_isFacetOf (n := n) i

/-- `octahedron_extension n` has exactly `2n` facets. -/
theorem ncard_facets
    {n : ℕ} :
    {F : Set ((Fin n → ℝ) × (Fin (n + n) → ℝ)) | IsFacetOf (octahedron_extension n) F}.ncard =
      n + n := by
  rw [facets_eq_range]
  simpa using Set.ncard_range_of_injective (f := fun i : Fin (n + n) ↦
    coordinateFace n i) <| by
      intro i j hij
      by_contra hne
      have hmem :
          graphVertex n i ∈ coordinateFace n j := by
        exact graphVertex_mem_coordinateFace (n := n) j ⟨i, hne⟩
      have hnot_mem :
          graphVertex n i ∉ coordinateFace n i := by
        intro hi
        rw [mem_coordinateFace_iff] at hi
        have hcoord : (graphVertex n i).2 i = 0 := hi.2
        simp [graphVertex, graphMap] at hcoord
      have hmem_self :
          graphVertex n i ∈ coordinateFace n i := by
        simpa [hij] using hmem
      exact hnot_mem hmem_self

end CrossPolytope.Lift

namespace CrossPolytope

/-- For a nonempty finite coordinate set, the supremum of the absolute scores equals
the supremum of their dot product with coefficients in the `ℓ¹` unit ball. -/
theorem sSup_abs_eq_sSup_dotProduct {m : ℕ} (t : Fin (Nat.succ m) → ℝ) :
    sSup (Set.range (fun j => |t j|)) =
      sSup {r : ℝ | ∃ u : Fin (Nat.succ m) → ℝ,
        u ∈ octahedron (Nat.succ m) ∧
        r = Finset.univ.sum (fun j => u j * t j)} := by
  classical
  set S : Set ℝ := Set.range (fun j : Fin (Nat.succ m) => |t j|)
  set T : Set ℝ := {r : ℝ | ∃ u : Fin (Nat.succ m) → ℝ,
    u ∈ octahedron (Nat.succ m) ∧
    r = Finset.univ.sum (fun j => u j * t j)}
  have hS_finite : S.Finite := by
    simpa [S] using (Set.finite_range (fun j : Fin (Nat.succ m) => |t j|))
  have hS_nonempty : S.Nonempty := by
    simpa [S] using (Set.range_nonempty (fun j : Fin (Nat.succ m) => |t j|))
  have hS_bdd : BddAbove S := hS_finite.bddAbove
  have hT_upper : ∀ r ∈ T, r ≤ sSup S := by
    intro r hr
    rcases hr with ⟨u, hu, rfl⟩
    have huSum := mem_octahedron_iff.mp hu
    have hsup_nonneg : 0 ≤ sSup S := by
      have h0 : |t (0 : Fin (Nat.succ m))| ≤ sSup S :=
        le_csSup hS_bdd ⟨0, rfl⟩
      exact (abs_nonneg _).trans h0
    calc
      Finset.univ.sum (fun j => u j * t j)
          ≤ Finset.univ.sum (fun j => |u j * t j|) := by
            refine Finset.sum_le_sum ?_
            intro j hj
            exact le_abs_self _
      _ = Finset.univ.sum (fun j => |u j| * |t j|) := by
            simp [abs_mul]
      _ ≤ Finset.univ.sum (fun j => |u j| * sSup S) := by
            refine Finset.sum_le_sum ?_
            intro j hj
            have htj : |t j| ≤ sSup S := le_csSup hS_bdd ⟨j, rfl⟩
            exact mul_le_mul_of_nonneg_left htj (abs_nonneg _)
      _ = (Finset.univ.sum (fun j => |u j|)) * sSup S := by
            simpa using
              (Finset.sum_mul (s := Finset.univ) (f := fun j => |u j|) (a := sSup S)).symm
      _ ≤ 1 * sSup S := by
            exact mul_le_mul_of_nonneg_right huSum hsup_nonneg
      _ = sSup S := by simp
  have hT_bdd : BddAbove T := ⟨sSup S, hT_upper⟩
  have hT_nonempty : T.Nonempty := by
    refine ⟨0, ?_⟩
    refine ⟨0, ?_, ?_⟩ <;> simp [mem_octahedron_iff]
  have h_le : sSup T ≤ sSup S :=
    (csSup_le_iff hT_bdd hT_nonempty).2 hT_upper
  have hSsup_mem : sSup S ∈ S := Set.Nonempty.csSup_mem hS_nonempty hS_finite
  have h_mem_T : sSup S ∈ T := by
    change sSup S ∈ Set.range (fun j : Fin (Nat.succ m) => |t j|) at hSsup_mem
    obtain ⟨j, hj⟩ := hSsup_mem
    change |t j| = sSup S at hj
    by_cases hneg : t j < 0
    · refine ⟨-Pi.single j 1, neg_single_mem j, ?_⟩
      rw [← hj, abs_of_neg hneg]
      have hfun : (fun i => (-(Pi.single j 1 : Fin (Nat.succ m) → ℝ)) i * t i) =
          Pi.single j (-t j) := by
        funext i
        by_cases hi : i = j
        · subst i
          simp
        · simp [Pi.single_eq_of_ne hi]
      rw [hfun]
      simp
    · refine ⟨Pi.single j 1, single_mem j, ?_⟩
      rw [← hj, abs_of_nonneg (le_of_not_gt hneg)]
      have hfun : (fun i => (Pi.single j 1 : Fin (Nat.succ m) → ℝ) i * t i) =
          Pi.single j (t j) := by
        funext i
        by_cases hi : i = j
        · subst i
          simp
        · simp [Pi.single_eq_of_ne hi]
      rw [hfun]
      simp
  have h_ge : sSup S ≤ sSup T := le_csSup hT_bdd h_mem_T
  exact le_antisymm h_ge h_le

/-- The `ℓ¹` unit ball in `Fin n → ℝ` is closed, convex, and bounded in the usual Pi norm. -/
theorem closed_convex_bounded (n : ℕ) :
    IsClosed (octahedron n) ∧ Convex ℝ (octahedron n) ∧
      Bornology.IsBounded (octahedron n) := by
  have hcont : Continuous (fun u : Fin n → ℝ => ∑ j, |u j|) :=
    continuous_finsetSum _ (fun j _ => continuous_abs.comp (continuous_apply j))
  have hclosed : IsClosed (octahedron n) := isClosed_Iic.preimage hcont
  refine ⟨hclosed, CrossPolytope.convex n,
    (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := 1)).subset ?_⟩
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  rw [Real.norm_eq_abs]
  exact (Finset.single_le_sum (fun i _ => abs_nonneg (u i)) (Finset.mem_univ j)).trans
    (mem_octahedron_iff.mp hu)

/-- A vector in a positive-dimensional `ℓ¹` unit ball is the difference of two
nonnegative blocks of combined mass one. -/
private theorem exists_signed_simplex_split {m : ℕ} {u : Fin (Nat.succ m) → ℝ}
    (hu : u ∈ octahedron (Nat.succ m)) :
    ∃ u1 u2 : Fin (Nat.succ m) → ℝ,
      (∀ j, 0 ≤ u1 j) ∧ (∀ j, 0 ≤ u2 j) ∧
      (∑ j, (u1 j + u2 j)) = 1 ∧ ∀ j, u j = u1 j - u2 j := by
  obtain ⟨z, hz⟩ := exists_mem_octahedron_extension_of_sum_abs_le_one
    (Nat.succ_pos m) (mem_octahedron_iff.mp hu)
  obtain ⟨hdiff, hsum, hpos, hneg⟩ := mem_octahedron_extension_iff.mp hz
  exact ⟨octahedron_extension_pos z, octahedron_extension_neg z, hpos, hneg, hsum,
    congrFun hdiff⟩

/-- The difference of two nonnegative blocks of combined mass one lies in the
`ℓ¹` unit ball. -/
private theorem sum_abs_sub_le_one_of_simplex_split {m : ℕ}
    {u1 u2 : Fin (Nat.succ m) → ℝ}
    (hu1 : ∀ j, 0 ≤ u1 j) (hu2 : ∀ j, 0 ≤ u2 j)
    (hsum : (∑ j, (u1 j + u2 j)) = 1) :
    (fun j => u1 j - u2 j) ∈ octahedron (Nat.succ m) := by
  apply mem_octahedron_of_extension (z := Fin.addCases u1 u2)
  · simp only [octahedron_extension_pos_addCases, octahedron_extension_neg_addCases]
    rfl
  · simpa using hsum
  · simpa using hu1
  · simpa using hu2

/-- In positive dimension, dot products with coefficients in the `ℓ¹` unit ball give
the same values as dot products with the differences of two nonnegative simplex blocks. -/
theorem dotProduct_valueSet_eq_signedSimplex {m : ℕ} (t : Fin (Nat.succ m) → ℝ) :
    {r : ℝ | ∃ u : Fin (Nat.succ m) → ℝ,
        u ∈ octahedron (Nat.succ m) ∧
        r = Finset.univ.sum (fun j => u j * t j)} =
      {r : ℝ | ∃ u1 u2 : Fin (Nat.succ m) → ℝ,
        (∀ j, 0 ≤ u1 j) ∧
        (∀ j, 0 ≤ u2 j) ∧
        (Finset.univ.sum (fun j => (u1 j + u2 j)) = 1) ∧
        r = Finset.univ.sum (fun j => (u1 j - u2 j) * t j)} := by
  ext r
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases exists_signed_simplex_split (u := u) hu with
      ⟨u1, u2, hu1, hu2, hsum, hdiff⟩
    refine ⟨u1, u2, hu1, hu2, hsum, ?_⟩
    have hfun : (fun j => u j * t j) = fun j => (u1 j - u2 j) * t j := by
      funext j
      simp [hdiff j]
    simp [hfun]
  · rintro ⟨u1, u2, hu1, hu2, hsum, rfl⟩
    refine ⟨fun j => u1 j - u2 j, ?_, rfl⟩
    exact sum_abs_sub_le_one_of_simplex_split hu1 hu2 hsum

/-- Joining the positive and negative simplices gives the octahedron. -/
lemma convexHull_neg_stdSimplex_union_eq_octahedron {r : ℕ} (hr : 0 < r) :
    convexHull ℝ
        (((fun z : Fin r → ℝ ↦ -z) '' standardSimplex ℝ (Fin r)) ∪
          standardSimplex ℝ (Fin r)) =
      octahedron r := by
  let V : Set (Fin r → ℝ) := Set.range (fun i : Fin r ↦ Pi.single i (1 : ℝ))
  have hsimplex : convexHull ℝ V = standardSimplex ℝ (Fin r) := by
    exact convexHull_range_single_eq_standardSimplex ℝ (Fin r)
  have hneg :
      convexHull ℝ ((fun z : Fin r → ℝ ↦ -z) '' V) =
        (fun z : Fin r → ℝ ↦ -z) '' standardSimplex ℝ (Fin r) := by
    -- Transport the simplex hull through negation once, before joining the two sides.
    simpa only [← Set.image_neg_eq_neg, hsimplex] using (convexHull_neg (𝕜 := ℝ) V)
  calc
    convexHull ℝ
          (((fun z : Fin r → ℝ ↦ -z) '' standardSimplex ℝ (Fin r)) ∪
            standardSimplex ℝ (Fin r)) =
        convexHull ℝ
          (convexHull ℝ ((fun z : Fin r → ℝ ↦ -z) '' V) ∪ convexHull ℝ V) := by
            rw [hneg, hsimplex]
    _ = convexHull ℝ (((fun z : Fin r → ℝ ↦ -z) '' V) ∪ V) := by
          rw [convexHull_convexHull_union_left, convexHull_convexHull_union_right]
    _ = octahedron r := by
          rw [octahedron_eq_convexHull_vertices hr]
          congr 1
          ext x
          constructor
          · rintro (⟨y, ⟨i, rfl⟩, rfl⟩ | hxV)
            · exact Or.inr ⟨i, rfl⟩
            · exact Or.inl hxV
          · rintro (hxV | ⟨i, rfl⟩)
            · exact Or.inr hxV
            · exact Or.inl ⟨Pi.single i (1 : ℝ), ⟨i, rfl⟩, rfl⟩

/-- Different sign patterns cut out different signed facets of the
octahedron. -/
lemma signedFace_injective {r : ℕ} :
    Function.Injective (fun S : Finset (Fin r) ↦ octahedron_signed_face r S) := by
  classical
  intro S T hST
  by_cases hEq : S = T
  · exact hEq
  have hdiff :
      ∃ i : Fin r, (i ∈ S ∧ i ∉ T) ∨ (i ∈ T ∧ i ∉ S) := by
    by_contra hNoDiff
    apply hEq
    ext i
    constructor
    · intro hiS
      by_contra hiT
      exact hNoDiff ⟨i, Or.inl ⟨hiS, hiT⟩⟩
    · intro hiT
      by_contra hiS
      exact hNoDiff ⟨i, Or.inr ⟨hiT, hiS⟩⟩
  rcases hdiff with ⟨i, hiST | hiTS⟩
  · have hmemS :
        octahedron_signed_vertex S i ∈ octahedron_signed_face r S :=
      octahedron_signed_vertex_mem_face S i
    have hmemT :
        octahedron_signed_vertex S i ∈ octahedron_signed_face r T := by
      simpa [hST] using hmemS
    rw [mem_octahedron_signed_face_iff] at hmemT
    -- The sign-compatible vertex for `S` violates the `T`-face equality once `i` changes sign.
    have hsum :
        signed_coordinate_sum T (octahedron_signed_vertex S i) = -1 := by
      simp [octahedron_signed_vertex, signed_coordinate_sum, hiST.1, hiST.2]
    linarith [hmemT.2]
  · have hmemT :
        octahedron_signed_vertex T i ∈ octahedron_signed_face r T :=
      octahedron_signed_vertex_mem_face T i
    have hmemS :
        octahedron_signed_vertex T i ∈ octahedron_signed_face r S := by
      simpa [hST] using hmemT
    rw [mem_octahedron_signed_face_iff] at hmemS
    -- Swapping the roles of `S` and `T` gives the same separating witness.
    have hsum :
        signed_coordinate_sum S (octahedron_signed_vertex T i) = -1 := by
      simp [octahedron_signed_vertex, signed_coordinate_sum, hiTS.1, hiTS.2]
    linarith [hmemS.2]

/-- The signed-facet family gives at least `2^r` facets of the
`r`-dimensional octahedron. -/
lemma facetCount_lowerBound {r : ℕ} (hr : 0 < r) :
    ((2 ^ r : ℕ) : ℕ∞) ≤
      {F : Set (Fin r → ℝ) | IsFacetOf (octahedron r) F}.encard := by
  classical
  let signedFace : Finset (Fin r) → Set (Fin r → ℝ) := fun S ↦ octahedron_signed_face r S
  have hsignedFace_inj :
      Set.InjOn signedFace (Set.univ : Set (Finset (Fin r))) := by
    intro S _ T _ hEq
    exact signedFace_injective hEq
  have hsignedFace_subset :
      signedFace '' (Set.univ : Set (Finset (Fin r))) ⊆
        {F : Set (Fin r → ℝ) | IsFacetOf (octahedron r) F} := by
    rintro F ⟨S, -, rfl⟩
    -- Every signed equality face is already a facet of the octahedron.
    exact octahedron_signed_face_isFacetOf hr S
  calc
    ((2 ^ r : ℕ) : ℕ∞) = (Set.univ : Set (Finset (Fin r))).encard := by
          simp
    _ = (signedFace '' (Set.univ : Set (Finset (Fin r)))).encard := by
          simpa [signedFace] using hsignedFace_inj.encard_image.symm
    _ ≤ {F : Set (Fin r → ℝ) | IsFacetOf (octahedron r) F}.encard :=
          Set.encard_mono hsignedFace_subset

end CrossPolytope

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import ReasLib.Analysis.Convex.FreeSet
public import ReasLib.Optimization.MixedInteger
import ReasLib.Analysis.Convex.Topology

/-!
# Lattice-free and mixed-integer-free convex sets

A lattice-free set has no integer point in its interior. A mixed-integer-free
set has no interior point whose designated integer coordinates are all integral.
Maximality is taken among convex supersets with the corresponding property.

The cylinder over a lattice-free set is mixed-integer-free. Conversely, a
full-dimensional maximal mixed-integer-free convex set is the cylinder over
its projection onto the integer coordinates, and the projection is maximal
lattice-free.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.2.2.
-/

public section

open Set
open scoped IntegerVectorNotation MixedIntegerNotation

section

variable {p : ℕ}

/-- A set `K ⊆ ℝ^p` is lattice-free when its interior contains no point of the embedded lattice
`ℤ^p ⊆ ℝ^p`. -/
@[expose] def is_lattice_free (K : Set (Fin p → ℝ)) : Prop :=
  is_free_of (ℤ^p) K

/-- A set is lattice-free exactly when no integer vector, viewed in `ℝ^p`, belongs to its
interior. -/
theorem is_lattice_free_iff
    {K : Set (Fin p → ℝ)} :
    is_lattice_free K ↔
      ∀ z : Fin p → ℤ, (Int.cast ∘ z) ∉ interior K := by
  rw [is_lattice_free, is_free_of_iff]
  constructor
  · intro h z
    exact h _ ((mem_integerVectors_iff).2 ⟨z, rfl⟩)
  · intro h x hx
    rcases (mem_integerVectors_iff).1 hx with ⟨z, rfl⟩
    exact h z

/-- If `K` is lattice-free, then every embedded integer point lies outside the interior of `K`. -/
theorem is_lattice_free.not_mem_interior
    {K : Set (Fin p → ℝ)}
    (hK : is_lattice_free K)
    {x : Fin p → ℝ}
    (hx : x ∈ ℤ^p) :
    x ∉ interior K :=
  is_free_of.not_mem_interior hK hx

/-- If `K ⊆ ℝ^p` is lattice-free, then the interior of the cylinder `K × ℝ^(n - p)`
contains no point of the mixed-integer lattice `ℤ^p × ℝ^(n - p)`. -/
theorem is_lattice_free.mixedIntegerCylinder
    {n p : ℕ} {K : Set (Fin p → ℝ)}
    (hK_lattice_free : is_lattice_free K) :
    is_free_of (ℤ^p×ℝ^(n - p)) (K ×ˢ (univ : Set (Fin (n - p) → ℝ))) := by
  rw [is_free_of_iff]
  intro x hx_lattice
  rw [interior_prod_eq, interior_univ]
  rintro ⟨hxK, -⟩
  exact hK_lattice_free.not_mem_interior (mem_mixed_integer_lattice_iff.mp hx_lattice) hxK

/-- A maximal lattice-free convex set is a convex lattice-free set that admits no larger convex
lattice-free superset. -/
@[expose] def is_maximal_lattice_free (K : Set (Fin p → ℝ)) : Prop :=
  is_maximal_free_of (ℤ^p) K

/-- `is_maximal_lattice_free K` unfolds to convexity, lattice-freeness, and maximality among
convex lattice-free supersets. -/
theorem is_maximal_lattice_free_iff
    {K : Set (Fin p → ℝ)} :
    is_maximal_lattice_free K ↔
      Convex ℝ K ∧
        is_lattice_free K ∧
          ∀ L : Set (Fin p → ℝ), K ⊆ L → Convex ℝ L → is_lattice_free L → L = K :=
  Iff.rfl

/-- A maximal lattice-free set is convex. -/
theorem is_maximal_lattice_free.convex
    {K : Set (Fin p → ℝ)}
    (hK : is_maximal_lattice_free K) :
    Convex ℝ K :=
  is_maximal_free_of.convex hK

/-- A maximal lattice-free set is lattice-free. -/
theorem is_maximal_lattice_free.lattice_free
    {K : Set (Fin p → ℝ)}
    (hK : is_maximal_lattice_free K) :
    is_lattice_free K :=
  is_maximal_free_of.free hK

/-- Maximality among convex lattice-free supersets gives equality with any larger convex
lattice-free superset. -/
theorem is_maximal_lattice_free.eq_of_subset
    {K : Set (Fin p → ℝ)}
    (hK : is_maximal_lattice_free K)
    {L : Set (Fin p → ℝ)}
    (hKL : K ⊆ L)
    (hL_convex : Convex ℝ L)
    (hL_lattice_free : is_lattice_free L) :
    L = K :=
  is_maximal_free_of.eq_of_subset hK hKL hL_convex hL_lattice_free

end

section MixedInteger

variable {n p : ℕ}
variable {C : Set (MixedRealPoint p (n - p))}

/-- A set in `MixedRealPoint p (n - p)` is mixed-integer-free when its interior contains no point
of `ℤ^p × ℝ^(n - p)`. -/
@[expose] def is_mixed_integer_free
    (C : Set (MixedRealPoint p (n - p))) : Prop :=
  is_free_of (ℤ^p×ℝ^(n - p)) C

/-- `is_mixed_integer_free C` unfolds to the assertion that no mixed-integer point lies in the
interior of `C`. -/
theorem is_mixed_integer_free_iff
    {C : Set (MixedRealPoint p (n - p))} :
    is_mixed_integer_free C ↔
      Disjoint (interior C) (ℤ^p×ℝ^(n - p)) :=
  Iff.rfl

/-- If `C` is mixed-integer-free, then no mixed-integer point lies in its interior. -/
theorem is_mixed_integer_free.not_mem_interior
    {C : Set (MixedRealPoint p (n - p))}
    (hC : is_mixed_integer_free C)
    {xy : MixedRealPoint p (n - p)}
    (hxy : xy ∈ ℤ^p×ℝ^(n - p)) :
    xy ∉ interior C :=
  is_free_of.not_mem_interior hC hxy

/-- A maximal mixed-integer-free convex set in `MixedRealPoint p (n - p)` is a convex
mixed-integer-free set that admits no larger convex mixed-integer-free superset. -/
@[expose] def is_maximal_mixed_integer_free
    (C : Set (MixedRealPoint p (n - p))) : Prop :=
  is_maximal_free_of (ℤ^p×ℝ^(n - p)) C

/-- `is_maximal_mixed_integer_free C` unfolds to convexity, mixed-integer-freeness, and
maximality among convex mixed-integer-free supersets. -/
theorem is_maximal_mixed_integer_free_iff
    {C : Set (MixedRealPoint p (n - p))} :
    is_maximal_mixed_integer_free C ↔
      Convex ℝ C ∧
        is_mixed_integer_free C ∧
          ∀ C' : Set (MixedRealPoint p (n - p)),
            C ⊆ C' → Convex ℝ C' → is_mixed_integer_free C' → C' = C :=
  Iff.rfl

/-- A maximal mixed-integer-free set is convex. -/
theorem is_maximal_mixed_integer_free.convex
    {C : Set (MixedRealPoint p (n - p))}
    (hC : is_maximal_mixed_integer_free C) :
    Convex ℝ C :=
  is_maximal_free_of.convex hC

/-- A maximal mixed-integer-free set is mixed-integer-free. -/
theorem is_maximal_mixed_integer_free.free
    {C : Set (MixedRealPoint p (n - p))}
    (hC : is_maximal_mixed_integer_free C) :
    is_mixed_integer_free C :=
  is_maximal_free_of.free hC

/-- Maximality among convex mixed-integer-free supersets gives equality with any larger convex
mixed-integer-free superset. -/
theorem is_maximal_mixed_integer_free.eq_of_subset
    {C C' : Set (MixedRealPoint p (n - p))}
    (hC : is_maximal_mixed_integer_free C)
    (hCC' : C ⊆ C')
    (hC'_convex : Convex ℝ C')
    (hC'_mixed_integer_free : is_mixed_integer_free C') :
    C' = C :=
  is_maximal_free_of.eq_of_subset hC hCC' hC'_convex hC'_mixed_integer_free

/-- For a convex set of full affine span in the mixed real space, first-coordinate projection
commutes with taking the interior. -/
theorem interior_fst_image_of_affineSpan_eq_top
    (hconvC : Convex ℝ C)
    (hfull : affineSpan ℝ C = ⊤) :
    interior (Prod.fst '' C) = Prod.fst '' interior C :=
  hconvC.interior_image_eq_image_interior_of_isOpenMap
    (hconvC.interior_nonempty_iff_affineSpan_eq_top.mpr hfull)
    (LinearMap.fst ℝ (Fin p → ℝ) (Fin (n - p) → ℝ)) continuous_fst isOpenMap_fst

/-- The first-coordinate projection of a convex mixed-integer-free set of full affine span is
lattice-free. -/
theorem is_mixed_integer_free.lattice_free_fst_image
    (hconvC : Convex ℝ C)
    (hfull : affineSpan ℝ C = ⊤)
    (hfreeC : is_mixed_integer_free C) :
    is_lattice_free (Prod.fst '' C) := by
  rw [is_lattice_free_iff]
  intro z hzInterior
  rw [interior_fst_image_of_affineSpan_eq_top hconvC hfull] at hzInterior
  rcases hzInterior with ⟨⟨x, y⟩, hxyInterior, hx⟩
  have hxyLattice : (x, y) ∈ (ℤ^p×ℝ^(n - p)) :=
    mem_mixed_integer_lattice_exists_iff.mpr ⟨z, hx⟩
  exact hfreeC.not_mem_interior hxyLattice hxyInterior

/-- Projecting the cylinder over `K` with the full real fiber onto its first coordinates
recovers `K`. -/
theorem fst_image_mixed_cylinder
    (K : Set (Fin p → ℝ)) :
    Prod.fst '' (K ×ˢ (Set.univ : Set (Fin (n - p) → ℝ))) = K :=
  Set.fst_image_prod K Set.univ_nonempty

/-- A maximal mixed-integer-free convex set coincides with the cylinder over any convex
lattice-free set containing its first-coordinate projection. -/
theorem is_maximal_mixed_integer_free.cylinder_eq_of_fst_image_subset
    {K : Set (Fin p → ℝ)}
    (hC : is_maximal_mixed_integer_free C)
    (hproj : Prod.fst '' C ⊆ K)
    (hconvK : Convex ℝ K)
    (hfreeK : is_lattice_free K) :
    K ×ˢ (Set.univ : Set (Fin (n - p) → ℝ)) = C := by
  have hsubset : C ⊆ K ×ˢ (Set.univ : Set (Fin (n - p) → ℝ)) := by
    intro xy hxy
    exact ⟨hproj ⟨xy, hxy, rfl⟩, mem_univ _⟩
  exact hC.eq_of_subset hsubset (hconvK.prod convex_univ) hfreeK.mixedIntegerCylinder

/-- The first-coordinate projection onto `ℝ^p` of a maximal mixed-integer-free convex set of full
affine span is a maximal lattice-free convex set. -/
theorem is_maximal_mixed_integer_free.maximal_lattice_free_fst_image
    (hfull : affineSpan ℝ C = ⊤)
    (hC : is_maximal_mixed_integer_free C) :
    is_maximal_lattice_free (Prod.fst '' C) := by
  have hconvC : Convex ℝ C := is_maximal_mixed_integer_free.convex hC
  have hfreeC : is_mixed_integer_free C := is_maximal_mixed_integer_free.free hC
  have hconvProjection : Convex ℝ (Prod.fst '' C) := by
    -- Convexity of `C` descends to its projection.
    simpa using
      hconvC.linear_image (LinearMap.fst ℝ (Fin p → ℝ) (Fin (n - p) → ℝ))
  have hfreeProjection : is_lattice_free (Prod.fst '' C) :=
    is_mixed_integer_free.lattice_free_fst_image hconvC hfull hfreeC
  rw [is_maximal_lattice_free_iff]
  refine ⟨hconvProjection, hfreeProjection, ?_⟩
  intro K hsubset hconvK hfreeK
  -- Maximality of `C` forces equality with every larger lattice-free cylinder.
  have hCylinderEq : K ×ˢ (Set.univ : Set (Fin (n - p) → ℝ)) = C :=
    is_maximal_mixed_integer_free.cylinder_eq_of_fst_image_subset hC hsubset hconvK hfreeK
  calc
    K = Prod.fst '' (K ×ˢ (Set.univ : Set (Fin (n - p) → ℝ))) := by
      symm
      exact fst_image_mixed_cylinder (n := n) (p := p) K
    _ = Prod.fst '' C := by rw [hCylinderEq]

/-- A maximal mixed-integer-free convex set of full affine span is the cylinder over its
first-coordinate projection, with the full real space as its second-coordinate fiber. -/
theorem is_maximal_mixed_integer_free.eq_fst_image_prod_univ
    (hfull : affineSpan ℝ C = ⊤)
    (hC : is_maximal_mixed_integer_free C) :
    C = (Prod.fst '' C) ×ˢ (Set.univ : Set (Fin (n - p) → ℝ)) := by
  have hconvC : Convex ℝ C := is_maximal_mixed_integer_free.convex hC
  have hfreeC : is_mixed_integer_free C := is_maximal_mixed_integer_free.free hC
  have hconvProjection : Convex ℝ (Prod.fst '' C) := by
    -- The projection remains convex because it is a linear image.
    simpa using
      hconvC.linear_image (LinearMap.fst ℝ (Fin p → ℝ) (Fin (n - p) → ℝ))
  have hfreeProjection : is_lattice_free (Prod.fst '' C) :=
    is_mixed_integer_free.lattice_free_fst_image hconvC hfull hfreeC
  -- Apply the cylinder comparison to the actual projection of `C`.
  symm
  exact is_maximal_mixed_integer_free.cylinder_eq_of_fst_image_subset hC
    Subset.rfl hconvProjection hfreeProjection

end MixedInteger

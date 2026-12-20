/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang, Yijie Wang, Yuhao Jiang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.Cone.Dual
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import ReasLib.Analysis.Convex.Cone
public import Mathlib.Data.Matrix.Mul
public import ReasLib.Analysis.Convex.PolarCone.Topology

/-!
# Algebraic and coordinate normal cones

At a point of a set, the algebraic normal cone consists of linear functionals
that are nonpositive on every displacement from that point to another point of
the set. Away from the set the normal cone is empty. In finite real coordinates
the same membership condition is expressed by the dot product and yields a
convex cone at each feasible point.

The algebraic polar of a nonempty closed convex cone in finite dimensions is
its normal cone at zero. Taking the origin normal cone of the polar in the
primal space recovers the original cone.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 3.
* R. Tyrrell Rockafellar, *Convex Analysis*, Sections 2 and 14.
-/

@[expose] public section

universe u

open scoped Pointwise

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The normal cone of a set at a point consists of the algebraic linear functionals that
are nonpositive on every feasible displacement, provided the point belongs to the set.
At a point outside the set, the normal cone is empty. -/
def normal_cone (S : Set E) (x : E) : Set (Module.Dual ℝ E) :=
  { y | x ∈ S ∧ y ∈ -PointedCone.dual (Module.Dual.eval ℝ E) (S -ᵥ ({x} : Set E)) }

@[inherit_doc normal_cone] notation:max "N[" S "](" x ")" => normal_cone S x

/-- At a feasible point, the normal cone is the negative dual cone of the set of feasible
displacements. -/
@[simp] lemma normal_cone_eq_polar_cone_of_mem (S : Set E) {x : E} (hx : x ∈ S) :
    normal_cone S x =
      (-PointedCone.dual (Module.Dual.eval ℝ E) (S -ᵥ ({x} : Set E)) :
        Set (Module.Dual ℝ E)) := by
  ext y
  simp [normal_cone, hx]

/-- At a point in the set, membership in the normal cone is equivalent to being nonpositive
on every feasible displacement. -/
lemma mem_normal_cone (S : Set E) {x : E} (hx : x ∈ S) (y : Module.Dual ℝ E) :
    y ∈ normal_cone S x ↔ ∀ z ∈ S, y (z - x) ≤ 0 := by
  rw [normal_cone_eq_polar_cone_of_mem S hx]
  change y ∈ -PointedCone.dual (Module.Dual.eval ℝ E) (S -ᵥ ({x} : Set E)) ↔
    ∀ z ∈ S, y (z - x) ≤ 0
  have hmem :
      y ∈ -PointedCone.dual (Module.Dual.eval ℝ E) (S -ᵥ ({x} : Set E)) ↔
        ∀ z ∈ S -ᵥ ({x} : Set E), y z ≤ 0 := by
    simp [PointedCone.mem_dual]
  rw [hmem, Set.vsub_singleton]
  constructor
  · intro hy z hz
    exact hy (z - x) ⟨z, hz, rfl⟩
  · intro hy
    rintro _ ⟨z, hz, rfl⟩
    exact hy z hz

/-- Outside the set, the normal cone is empty. -/
lemma normal_cone_eq_empty_of_not_mem (S : Set E) {x : E} (hx : x ∉ S) :
    normal_cone S x = ∅ := by
  ext y
  simp [normal_cone, hx]

/-- Membership in the normal cone requires feasibility and a nonpositive value on
every feasible displacement. -/
lemma mem_normal_cone_iff {S : Set E} {x : E} {y : Module.Dual ℝ E} :
    y ∈ normal_cone S x ↔ x ∈ S ∧ ∀ z ∈ S, y (z - x) ≤ 0 := by
  by_cases hx : x ∈ S
  · simp only [hx, true_and]
    exact mem_normal_cone S hx y
  · simp [normal_cone_eq_empty_of_not_mem S hx, hx]

end

/-- A vector `x*` is normal to a convex set `C` at a point `a ∈ C` if
`⟪x - a, x*⟫ ≤ 0` for every `x ∈ C`; the set of all vectors normal to `C` at `a`
is called the normal cone to `C` at `a`. -/
def Set.IsCoordinateNormal (n : Nat) (C : Set (Fin n → Real)) (a xstar : Fin n → Real) : Prop :=
  a ∈ C ∧ ∀ x ∈ C, (x - a) ⬝ᵥ xstar ≤ 0

/-- The coordinate normal cone to `C` at `a` is the set of vectors normal to `C` at `a`.
It is empty when `a ∉ C`. -/
def Set.coordinateNormalCone (n : Nat) (C : Set (Fin n → Real)) (a : Fin n → Real) :
    Set (Fin n → Real) :=
  {xstar : Fin n → Real | Set.IsCoordinateNormal n C a xstar}

/-- A vector is in the coordinate normal cone precisely when the basepoint is feasible and
the dot product with every feasible displacement is nonpositive. -/
theorem Set.mem_coordinateNormalCone_iff (n : Nat) (C : Set (Fin n → ℝ))
    (a xstar : Fin n → ℝ) :
    xstar ∈ Set.coordinateNormalCone n C a ↔ a ∈ C ∧ ∀ x ∈ C, (x - a) ⬝ᵥ xstar ≤ 0 :=
  Iff.rfl

/-- The normal cone at `a` is closed under addition. -/
lemma Set.coordinateNormalCone_add_mem (n : Nat) (C : Set (Fin n → Real)) (a : Fin n → Real)
    {xstar1 : Fin n → Real} (hx1 : xstar1 ∈ Set.coordinateNormalCone n C a)
    {xstar2 : Fin n → Real} (hx2 : xstar2 ∈ Set.coordinateNormalCone n C a) :
    xstar1 + xstar2 ∈ Set.coordinateNormalCone n C a := by
  rcases hx1 with ⟨ha1, hx1⟩
  rcases hx2 with ⟨_, hx2⟩
  refine ⟨ha1, ?_⟩
  intro x hxC
  have h1 : (x - a) ⬝ᵥ xstar1 ≤ 0 := hx1 x hxC
  have h2 : (x - a) ⬝ᵥ xstar2 ≤ 0 := hx2 x hxC
  have hsum : (x - a) ⬝ᵥ xstar1 + (x - a) ⬝ᵥ xstar2 ≤ 0 := add_nonpos h1 h2
  simpa [dotProduct_add] using hsum

/-- The normal cone at `a` is closed under positive scalar multiplication. -/
lemma Set.coordinateNormalCone_smul_mem (n : Nat) (C : Set (Fin n → Real)) (a : Fin n → Real)
    {xstar : Fin n → Real} (hx : xstar ∈ Set.coordinateNormalCone n C a) {t : Real} (ht : 0 < t) :
    t • xstar ∈ Set.coordinateNormalCone n C a := by
  rcases hx with ⟨ha, hx⟩
  refine ⟨ha, ?_⟩
  intro x hxC
  rw [dotProduct_smul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos ht.le (hx x hxC)

/-- For a convex set `C ⊆ ℝ^n` and a point `a ∈ C`, the normal cone to
`C` at `a` is a convex cone. -/
theorem Set.isConvexCone_coordinateNormalCone (n : Nat) (C : Set (Fin n → Real)) (a : Fin n → Real)
    (_hC : Convex Real C) (_ha : a ∈ C) :
    IsConvexCone n (Set.coordinateNormalCone n C a) := by
  refine (isConvexCone_iff_add_closed_and_pos_smul_closed n (Set.coordinateNormalCone n C a)).2 ?_
  refine ⟨?_, ?_⟩
  · intro x hx y hy
    exact Set.coordinateNormalCone_add_mem n C a hx hy
  · intro x hx t ht
    exact Set.coordinateNormalCone_smul_mem n C a hx ht

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The normal cone to a set `C` at the origin, modeled in the dual space: `N(0 | C)`. -/
def normalConeAtOrigin (C : Set E) : Set (Module.Dual ℝ E) :=
  {φ : Module.Dual ℝ E | ∀ x ∈ C, φ x ≤ 0}


/-- The normal cone to a set `C` in the dual space at the origin, modeled in the primal space:
`N(0 | C)`. -/
def normalConeAtOriginDual (C : Set (Module.Dual ℝ E)) : Set E :=
  {x : E | ∀ φ ∈ C, φ x ≤ 0}


/-- The polar cone agrees with the normal cone to the set at the origin (in the dual space). -/
lemma polarCone_eq_normalConeAtOrigin (K : Set E) :
    (↑(polar_cone (E := E) K) : Set (Module.Dual ℝ E)) = normalConeAtOrigin (E := E) K := by
  ext φ
  simp [normalConeAtOrigin, mem_polarCone_iff]


/-- The normal cone at the origin in the primal agrees with the dual cone defined via evaluation. -/
lemma normalConeAtOriginDual_eq_pointedCone_dual_flip (C : Set (Module.Dual ℝ E)) :
    normalConeAtOriginDual (E := E) C =
      PointedCone.dual (R := ℝ)
        ((-LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ))).flip C := by
  ext x
  constructor
  · intro hx
    refine
      (PointedCone.mem_dual (p :=
        ((-LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ))).flip) (s := C) (y := x)).2 ?_
    intro φ hφ
    have hxle : φ x ≤ 0 := by
      have : ∀ ψ ∈ C, ψ x ≤ 0 := by
        simpa [normalConeAtOriginDual] using hx
      exact this φ hφ
    have : 0 ≤ -(φ x) := (neg_nonneg).2 hxle
    simpa [LinearMap.flip_apply, LinearMap.neg_apply, LinearMap.applyₗ_apply_apply] using this
  · intro hx
    -- Unfold the normal cone and rewrite the `PointedCone` inequality.
    have hx' :
        ∀ ⦃φ : Module.Dual ℝ E⦄,
          φ ∈ C →
            0 ≤ ((-LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ))).flip φ x := by
      simpa [PointedCone.mem_dual] using hx
    refine (by
      simp [normalConeAtOriginDual]
      intro φ hφ
      have h0 := hx' (φ := φ) hφ
      have : 0 ≤ -(φ x) := by
        simpa [LinearMap.flip_apply, LinearMap.neg_apply, LinearMap.applyₗ_apply_apply] using h0
      exact (neg_nonneg).1 this)

/-- For a nonempty closed convex cone in a finite-dimensional Hausdorff locally convex real
module, its algebraic polar is its origin normal cone, and the primal origin normal cone
of the polar recovers the original cone. -/
theorem polarCone_eq_normalConeAtOrigin_and_normalConeAtOriginDual_polarCone_eq
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] [FiniteDimensional ℝ E] [LocallyConvexSpace ℝ E]
    (K : ConvexCone ℝ E) (hKne : (K : Set E).Nonempty) (hKclosed : IsClosed (K : Set E)) :
    (↑(polar_cone (E := E) (K : Set E)) : Set (Module.Dual ℝ E)) = normalConeAtOrigin (E := E) (K : Set E) ∧
      (K : Set E) = normalConeAtOriginDual (E := E) ((↑(polar_cone (E := E) (K : Set E)) : Set (Module.Dual ℝ E))) := by
  refine ⟨?_, ?_⟩
  · simpa using polarCone_eq_normalConeAtOrigin (E := E) (K := (K : Set E))
  ·
    have hdual :
        normalConeAtOriginDual (E := E) ((↑(polar_cone (E := E) (K : Set E)) : Set (Module.Dual ℝ E))) =
          closure (K : Set E) := by
      calc
        normalConeAtOriginDual (E := E) ((↑(polar_cone (E := E) (K : Set E)) : Set (Module.Dual ℝ E))) =
            PointedCone.dual (R := ℝ)
              ((-LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ))).flip
              ((↑(polar_cone (E := E) (K : Set E)) : Set (Module.Dual ℝ E))) := by
            simpa using
              (normalConeAtOriginDual_eq_pointedCone_dual_flip (E := E)
                (C := (↑(polar_cone (E := E) (K : Set E)) : Set (Module.Dual ℝ E))))
        _ = closure (K : Set E) := polarCone_polar_eq_closure (E := E) (K := K) hKne
    exact (hKclosed.closure_eq).symm.trans hdual.symm

end

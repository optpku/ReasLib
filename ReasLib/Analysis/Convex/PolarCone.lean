/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang, Yijie Wang, Yuhao Jiang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.Cone.Dual
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
public import ReasLib.Analysis.Convex.Cone

/-!
# Polar cones in the algebraic dual

The polar cone of a set consists of the linear functionals that are
nonpositive on it. It is the negative of the dual cone for the evaluation
pairing, and is the intersection of the corresponding homogeneous
half-spaces. Inclusion is reversed, and taking the convex cone hull of
the original set leaves its polar cone unchanged.

For a submodule the polar cone is its dual annihilator. The polar cone is
the whole algebraic dual exactly when the original set is contained in
the origin singleton. The pointwise inequalities also describe the
polar in the reverse direction using the flipped evaluation pairing.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 2.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 14.
-/

@[expose] public section

universe u

open scoped Pointwise

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The polar cone of a set `K` consists of the algebraic linear functionals that are
nonpositive on every point of `K`: it is the negative of the dual cone of `K` under
the evaluation pairing. -/
def polar_cone (K : Set E) : PointedCone ℝ (Module.Dual ℝ E) :=
  -PointedCone.dual (Module.Dual.eval ℝ E) K

/-- Membership in the polar cone of `K` is equivalent to being nonpositive on every
point of `K`. -/
@[simp] lemma mem_polar_cone (K : Set E) (y : Module.Dual ℝ E) :
    y ∈ polar_cone K ↔ ∀ x ∈ K, y x ≤ 0 := by
  simp [polar_cone, PointedCone.mem_dual]

/-- The polar cone of `K` is the negative of the dual cone of `K` under the
evaluation pairing. -/
lemma polar_cone_eq_neg_dual (K : Set E) :
    polar_cone K = -PointedCone.dual (Module.Dual.eval ℝ E) K := rfl

/-- The polar cone of a set contained in the origin singleton is the entire algebraic dual. -/
theorem polar_cone_eq_univ_of_subset_singleton_zero {S : Set E} (hS : S ⊆ ({0} : Set E)) :
    (polar_cone S : Set (Module.Dual ℝ E)) = Set.univ := by
  refine Set.eq_univ_of_forall fun φ => (mem_polar_cone S φ).mpr ?_
  intro x hx
  rw [Set.mem_singleton_iff.mp (hS hx), map_zero]

/-- The polar cone is the entire algebraic dual exactly when the set is contained in the origin
singleton. -/
theorem polar_cone_eq_univ_iff_subset_singleton_zero (S : Set E) :
    (polar_cone S : Set (Module.Dual ℝ E)) = Set.univ ↔ S ⊆ ({0} : Set E) := by
  refine ⟨?_, polar_cone_eq_univ_of_subset_singleton_zero⟩
  intro h x hx
  refine Set.mem_singleton_iff.mpr ((Module.forall_dual_apply_eq_zero_iff ℝ x).mp ?_)
  have hnonpos (φ : Module.Dual ℝ E) : φ x ≤ 0 := by
    have hmem : φ ∈ (polar_cone S : Set (Module.Dual ℝ E)) := by
      rw [h]
      exact Set.mem_univ _
    exact (mem_polar_cone S φ).mp hmem x hx
  intro φ
  exact le_antisymm (hnonpos φ) (neg_nonpos.mp (by simpa only [LinearMap.neg_apply] using hnonpos (-φ)))

/-- A set containing zero equals the origin singleton exactly when its polar cone is the entire
algebraic dual. -/
theorem eq_singleton_zero_iff_polar_cone_eq_univ {S : Set E} (h0 : (0 : E) ∈ S) :
    S = ({0} : Set E) ↔ (polar_cone S : Set (Module.Dual ℝ E)) = Set.univ := by
  rw [polar_cone_eq_univ_iff_subset_singleton_zero]
  exact ⟨fun h => h.subset, fun h => subset_antisymm h (Set.singleton_subset_iff.mpr h0)⟩

end


namespace PointedCone

/-- The polar cone of a bundled pointed cone, viewed as a set in the dual space. -/
abbrev polarCone {E : Type u} [AddCommGroup E] [Module ℝ E] (K : PointedCone ℝ E) : Set (Module.Dual ℝ E) :=
  polar_cone (K : Set E)

/-- Membership in the polar cone of a bundled pointed cone agrees with the underlying set view. -/
@[simp] theorem mem_polarCone {E : Type u} [AddCommGroup E] [Module ℝ E] (K : PointedCone ℝ E) (y : Module.Dual ℝ E) :
    y ∈ K.polarCone ↔ y ∈ polar_cone (K : Set E) :=
  Iff.rfl

end PointedCone

/-- The polar cone of a real submodule is its dual annihilator because a linear
functional that is nonpositive on the submodule must vanish there. -/
theorem polar_cone_submodule_eq_dualAnnihilator
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ E) :
    polar_cone (W : Set E) = W.dualAnnihilator := by
  ext φ
  rw [mem_polar_cone]
  constructor
  · intro h
    change φ ∈ W.dualAnnihilator
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    -- Test the polar inequality on `w` and `-w` to upgrade nonpositivity to equality.
    have hle : φ w ≤ 0 := h w hw
    have hneg : φ (-w) ≤ 0 := h (-w) (by simpa using W.neg_mem hw)
    have hge : 0 ≤ φ w := by
      have hneg' : -φ w ≤ 0 := by simpa using hneg
      exact neg_nonpos.mp hneg'
    exact le_antisymm hle hge
  · intro h
    change φ ∈ W.dualAnnihilator at h
    rw [Submodule.mem_dualAnnihilator] at h
    -- Vanishing on the submodule is stronger than the polar-cone inequality.
    intro w hw
    simp [h w hw]

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- An algebraic functional belongs to the polar cone of `K` exactly when it is
nonpositive at every point of `K`. -/
lemma mem_polarCone_iff (K : Set E) (φ : Module.Dual ℝ E) :
    φ ∈ (polar_cone K : Set (Module.Dual ℝ E)) ↔ ∀ x, x ∈ K → φ x ≤ 0 :=
  mem_polar_cone K φ


/-- An algebraic functional belongs to the polar cone of a submodule exactly when it
annihilates the submodule. -/
lemma mem_polarCone_submodule_iff_mem_dualAnnihilator (K : Submodule ℝ E) (φ : Module.Dual ℝ E) :
    φ ∈ (polar_cone (K : Set E) : Set (Module.Dual ℝ E)) ↔ φ ∈ K.dualAnnihilator := by
  rw [polar_cone_submodule_eq_dualAnnihilator]
  rfl

/-- The convex cone of points where a linear functional is nonpositive. -/
def nonposCone (φ : Module.Dual ℝ E) : ConvexCone ℝ E where
  carrier := {x : E | φ x ≤ 0}
  add_mem' := by
    intro x hx y hy
    simpa [map_add] using add_nonpos hx hy
  smul_mem' := by
    intro c hc x hx
    -- `φ (c • x) = c * φ x` and `c ≥ 0`, `φ x ≤ 0`.
    have hc' : 0 ≤ c := le_of_lt hc
    simpa [LinearMap.map_smul, smul_eq_mul] using (mul_nonpos_of_nonneg_of_nonpos hc' hx)


/-- A point belongs to the functional’s nonpositive cone iff its value is nonpositive. -/
@[simp] lemma mem_nonposCone_iff (φ : Module.Dual ℝ E) (x : E) :
    x ∈ nonposCone (E := E) φ ↔ φ x ≤ 0 :=
  Iff.rfl


/-- A linear functional belongs to the polar cone of a convex cone hull exactly
when it is nonpositive on every generator. -/
theorem mem_polarCone_convexConeHull_iff (K : Set E) (φ : Module.Dual ℝ E) :
    φ ∈ polar_cone (ConvexCone.hull ℝ K : Set E) ↔ ∀ x ∈ K, φ x ≤ 0 := by
  rw [mem_polar_cone]
  constructor
  · intro h x hx
    exact h x (ConvexCone.subset_hull hx)
  · intro h x hx
    have hle : ConvexCone.hull ℝ K ≤ nonposCone φ :=
      ConvexCone.hull_le_iff.mpr fun z hz => (mem_nonposCone_iff φ z).mpr (h z hz)
    exact (mem_nonposCone_iff φ x).mp (hle hx)

/-- The algebraic polar cone is unchanged by taking the convex-cone hull of its generators. -/
theorem polar_cone_hull_eq (S : Set E) :
    (polar_cone (ConvexCone.hull ℝ S : Set E) : Set (Module.Dual ℝ E)) =
      (polar_cone S : Set (Module.Dual ℝ E)) := by
  ext φ
  exact (mem_polarCone_convexConeHull_iff S φ).trans (mem_polarCone_iff S φ).symm

/-- If a linear functional is nonpositive on a generating set, it is nonpositive on the cone hull. -/
private lemma hull_le_nonposCone_of_forall_range {I : Type*} (a : I → E) (φ : Module.Dual ℝ E)
    (h : ∀ i, φ (a i) ≤ 0) :
    ConvexCone.hull ℝ (Set.range a) ≤ nonposCone (E := E) φ := by
  refine (ConvexCone.hull_le_iff (C := nonposCone (E := E) φ) (s := Set.range a)).2 ?_
  rintro _ ⟨i, rfl⟩
  simpa [mem_nonposCone_iff] using h i


/-- If a linear functional is nonpositive on each generator `a i`, it is nonpositive on the hull. -/
lemma le_zero_on_hull_of_le_zero_on_generators {I : Type*} (a : I → E) (φ : Module.Dual ℝ E)
    (h : ∀ i, φ (a i) ≤ 0) :
    ∀ x, x ∈ (ConvexCone.hull ℝ (Set.range a) : Set E) → φ x ≤ 0 := by
  intro x hx
  have hx' : x ∈ (nonposCone (E := E) φ : Set E) :=
    (hull_le_nonposCone_of_forall_range (a := a) (φ := φ) h) hx
  simpa [mem_nonposCone_iff] using hx'


/-- The polar of the convex cone generated by a nonempty family, with the origin included,
consists of functionals that are nonpositive on every generator. -/
theorem polarCone_convexConeGenerated_range_eq {I : Type*} [Nonempty I] (a : I → E) :
    (polar_cone (Set.insert (0 : E) (ConvexCone.hull ℝ (Set.range a) : Set E)) :
      Set (Module.Dual ℝ E)) =
      {φ : Module.Dual ℝ E | ∀ i : I, φ (a i) ≤ 0} := by
  classical
  let K : Set E := ((ConvexCone.hull ℝ (Set.range a) : ConvexCone ℝ E) : Set E)
  ext φ
  constructor
  · intro hφ i
    have hle : ∀ x, x ∈ Set.insert (0 : E) K → φ x ≤ 0 :=
      (mem_polarCone_iff (E := E) (K := Set.insert (0 : E) K) (φ := φ)).1 hφ
    have haK : a i ∈ K := by
      have : a i ∈ Set.range a := ⟨i, rfl⟩
      exact (ConvexCone.subset_hull (s := Set.range a)) this
    exact hle (a i) (Set.mem_insert_of_mem _ haK)
  · intro hφ
    refine (mem_polarCone_iff (E := E) (K := Set.insert (0 : E) K) (φ := φ)).2 ?_
    intro x hx
    rcases (Set.mem_insert_iff).1 hx with rfl | hxK
    · simp
    ·
      exact
        le_zero_on_hull_of_le_zero_on_generators (E := E) (a := a) (φ := φ) hφ x (by
          simpa [K] using hxK)


/-- Membership in the polar of `polarCone K`, expressed as a pointwise inequality. -/
lemma mem_polarCone_polar_iff (K : Set E) (x : E) :
    x ∈
        PointedCone.dual (R := ℝ)
          ((-LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ))).flip ((↑(polar_cone (E := E) K) : Set (Module.Dual ℝ E))) ↔
      ∀ φ : Module.Dual ℝ E, (∀ y, y ∈ K → φ y ≤ 0) → φ x ≤ 0 := by
  constructor
  · intro hx φ hφ
    have hx' :
        ∀ ⦃ψ : Module.Dual ℝ E⦄,
          ψ ∈ (↑(polar_cone (E := E) K) : Set (Module.Dual ℝ E)) →
            0 ≤
              ((-LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ))).flip ψ x := by
      simpa [PointedCone.mem_dual] using hx
    have hφmem : φ ∈ (↑(polar_cone (E := E) K) : Set (Module.Dual ℝ E)) :=
      (mem_polarCone_iff (E := E) (K := K) (φ := φ)).2 hφ
    have : 0 ≤
        ((-LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ))).flip φ x := hx' hφmem
    have : 0 ≤ -(φ x) := by
      simpa [LinearMap.flip_apply, LinearMap.neg_apply, LinearMap.applyₗ_apply_apply] using this
    exact (neg_nonneg).1 this
  · intro hx
    refine (PointedCone.mem_dual (p :=
      ((-LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ))).flip)
      (s := (↑(polar_cone (E := E) K) : Set (Module.Dual ℝ E))) (y := x)).2 ?_
    intro φ hφ
    have hφ' : ∀ y, y ∈ K → φ y ≤ 0 :=
      (mem_polarCone_iff (E := E) (K := K) (φ := φ)).1 hφ
    have hxle : φ x ≤ 0 := hx φ hφ'
    have : 0 ≤ -(φ x) := (neg_nonneg).2 hxle
    simpa [LinearMap.flip_apply, LinearMap.neg_apply, LinearMap.applyₗ_apply_apply] using this


/-- `polarCone K` is an intersection of pointwise half-spaces. -/
lemma polarCone_eq_iInter (K : Set E) :
    (↑(polar_cone (E := E) K) : Set (Module.Dual ℝ E)) =
      ⋂ x : E, ⋂ (_ : x ∈ K), {φ : Module.Dual ℝ E | φ x ≤ 0} := by
  classical
  ext φ
  constructor
  · intro hφ
    have hle : ∀ x, x ∈ K → φ x ≤ 0 :=
      (mem_polarCone_iff (E := E) (K := K) (φ := φ)).1 hφ
    refine Set.mem_iInter.2 (fun x => Set.mem_iInter.2 (fun hx => ?_))
    exact hle x hx
  · intro hφ
    have hle : ∀ x, x ∈ K → φ x ≤ 0 := by
      intro x hx
      exact (Set.mem_iInter.1 (Set.mem_iInter.1 hφ x) hx)
    exact (mem_polarCone_iff (E := E) (K := K) (φ := φ)).2 hle


/-- `polarCone` is order-reversing: enlarging the set shrinks its polar cone. -/
lemma polarCone_antitone {A B : Set E} (hAB : A ⊆ B) :
    (↑(polar_cone (E := E) B) : Set (Module.Dual ℝ E)) ⊆ (↑(polar_cone (E := E) A) : Set (Module.Dual ℝ E)) := by
  intro φ hφ
  refine (mem_polarCone_iff (E := E) (K := A) (φ := φ)).2 ?_
  intro x hx
  have hφ' : ∀ x, x ∈ B → φ x ≤ 0 :=
    (mem_polarCone_iff (E := E) (K := B) (φ := φ)).1 hφ
  exact hφ' x (hAB hx)

end

namespace PointedCone

/-- Membership in a dual cone with respect to the flipped evaluation pairing is exactly a
pointwise nonpositivity condition. -/
lemma mem_dual_neg_flip_eval_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set (Module.Dual ℝ E)) (x : E) :
    x ∈
        (PointedCone.dual (R := ℝ)
              ((-LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ))).flip S :
            Set E) ↔
      ∀ φ : Module.Dual ℝ E, φ ∈ S → φ x ≤ 0 := by
  constructor
  · intro hx φ hφ
    have hx' :
        ∀ ⦃ψ : Module.Dual ℝ E⦄,
          ψ ∈ S →
            0 ≤
              ((-LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ))).flip ψ x := by
      simpa [PointedCone.mem_dual] using hx
    have : 0 ≤ ((-LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ))).flip φ x := hx' hφ
    have : 0 ≤ -(φ x) := by
      simpa [LinearMap.flip_apply, LinearMap.neg_apply, LinearMap.applyₗ_apply_apply] using this
    exact (neg_nonneg).1 this
  · intro hx
    refine
      (PointedCone.mem_dual
            (p := ((-LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ))).flip) (s := S)
            (y := x)).2 ?_
    intro φ hφ
    have hxle : φ x ≤ 0 := hx φ hφ
    have : 0 ≤ -(φ x) := (neg_nonneg).2 hxle
    simpa [LinearMap.flip_apply, LinearMap.neg_apply, LinearMap.applyₗ_apply_apply] using this

end PointedCone

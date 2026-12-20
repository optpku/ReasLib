/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Process
public import ReasLib.Analysis.Convex.Orientation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Topology.Instances.Matrix

/-!
# Adjoint convex processes

An oriented adjoint compares two real pairings at every point of the original
graph. The input orientation determines the direction of the inequality, and
the adjoint has the opposite orientation. The constructions specialize to
algebraic dual evaluation and to the coordinate dot product.

Inverting the adjoint fibers agrees with taking the adjoint of the inverse map
with exchanged pairings and reversed input orientation. For a singleton-valued
linear process, the algebraic adjoint is the singleton-valued dual map.
The coordinate adjoint is itself a convex process with a closed graph and
closed convex fibers. The module also gives a fiber inclusion for Minkowski
sums and a fiber identity for positive scaling.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 39.
-/

@[expose] public section

namespace ConvexProcess

/-- A set-valued mapping `X ⇉ Y` together with a choice of orientation (supremum/infimum), used to
record whether the mapping is being treated via an indicator (supremum) or negative indicator
(infimum) convention. -/
structure OrientedSetValuedMap (X Y : Type*) where
  /-- The underlying set-valued mapping. -/
  toSetValued : X → Set Y
  /-- The chosen orientation. -/
  orientation : ConvexSetOrientation

namespace OrientedSetValuedMap

/-- The adjoint defined by two real-valued pairings compares their evaluations on
every graph point. For supremum input the input pairing is at least the output
pairing, and for infimum input the inequality reverses. The output orientation
is opposite to the input orientation. -/
def adjointOfPairings {U X UStar XStar : Type*} (o : ConvexSetOrientation)
    (A : U → Set X) (pairU : UStar → U → ℝ) (pairX : XStar → X → ℝ) :
    OrientedSetValuedMap XStar UStar where
  toSetValued xStar := {uStar | ∀ u x, x ∈ A u →
    match o with
    | .supremum => pairX xStar x ≤ pairU uStar u
    | .infimum => pairU uStar u ≤ pairX xStar x}
  orientation := o.opposite

/-- Membership in a paired adjoint fiber is the oriented comparison at every graph point. -/
theorem mem_adjointOfPairings_iff {U X UStar XStar : Type*} (o : ConvexSetOrientation)
    (A : U → Set X) (pairU : UStar → U → ℝ) (pairX : XStar → X → ℝ)
    (xStar : XStar) (uStar : UStar) :
    uStar ∈ (adjointOfPairings o A pairU pairX).toSetValued xStar ↔
      ∀ u x, x ∈ A u →
        match o with
        | .supremum => pairX xStar x ≤ pairU uStar u
        | .infimum => pairU uStar u ≤ pairX xStar x := Iff.rfl

/-- The paired adjoint has the opposite orientation from its input. -/
@[simp] theorem adjointOfPairings_orientation {U X UStar XStar : Type*}
    (o : ConvexSetOrientation) (A : U → Set X)
    (pairU : UStar → U → ℝ) (pairX : XStar → X → ℝ) :
    (adjointOfPairings o A pairU pairX).orientation = o.opposite := rfl

/-- Inverting the adjoint fibers gives the adjoint of the inverse map when the
pairings are exchanged and the inverse map is given the opposite orientation. -/
theorem inverse_adjointOfPairings {U X UStar XStar : Type*} (o : ConvexSetOrientation)
    (A : U → Set X) (pairU : UStar → U → ℝ) (pairX : XStar → X → ℝ) :
    SetValuedOperator.inverse (adjointOfPairings o A pairU pairX).toSetValued =
      (adjointOfPairings o.opposite (SetValuedOperator.inverse A) pairX pairU).toSetValued := by
  funext uStar
  apply Set.ext
  intro xStar
  change uStar ∈ (adjointOfPairings o A pairU pairX).toSetValued xStar ↔
    xStar ∈ (adjointOfPairings o.opposite (SetValuedOperator.inverse A) pairX pairU).toSetValued uStar
  rw [mem_adjointOfPairings_iff, mem_adjointOfPairings_iff]
  cases o <;> exact ⟨fun h x u hxu => h u x hxu, fun h u x hxu => h x u hxu⟩

end OrientedSetValuedMap

/-- The algebraic-dual adjoint of an oriented convex process uses the evaluation
pairing on each of the two coordinate spaces. -/
def adjointOriented {m n : ℕ} (o : ConvexSetOrientation) (A : ConvexProcess m n) :
    OrientedSetValuedMap (Module.Dual ℝ (Fin n → ℝ)) (Module.Dual ℝ (Fin m → ℝ)) :=
  OrientedSetValuedMap.adjointOfPairings o A.toSetValued
    (fun uStar u => uStar u) (fun xStar x => xStar x)

/-- The algebraic-dual adjoint for supremum input is infimum oriented. Its fiber
at `xStar` contains exactly the dual vectors `uStar` with
`uStar u ≥ xStar x` for all graph points `(u, x)`. -/
def adjoint {m n : ℕ} (A : ConvexProcess m n) :
    OrientedSetValuedMap (Module.Dual ℝ (Fin n → ℝ)) (Module.Dual ℝ (Fin m → ℝ)) :=
  adjointOriented .supremum A

/-- A dual vector belongs to the adjoint fiber exactly when its evaluation is at
least the paired evaluation at every point of the process graph. -/
theorem mem_adjoint_iff {m n : ℕ} (A : ConvexProcess m n)
    (xStar : Module.Dual ℝ (Fin n → ℝ)) (uStar : Module.Dual ℝ (Fin m → ℝ)) :
    uStar ∈ (adjoint A).toSetValued xStar ↔
      ∀ u x, x ∈ A.toSetValued u → uStar u ≥ xStar x := Iff.rfl

/-- The inverse of the algebraic-dual adjoint has the fibers of the adjoint of the
inverse process with its input orientation switched. -/
theorem inverse_adjointOriented {m n : ℕ} (o : ConvexSetOrientation) (A : ConvexProcess m n) :
    SetValuedOperator.inverse (adjointOriented o A).toSetValued =
      (adjointOriented o.opposite A.inverse).toSetValued :=
  OrientedSetValuedMap.inverse_adjointOfPairings o A.toSetValued
    (fun (uStar : Module.Dual ℝ (Fin m → ℝ)) u => uStar u)
    (fun (xStar : Module.Dual ℝ (Fin n → ℝ)) x => xStar x)

private theorem mem_inverse_adjoint_iff {m n : ℕ} (A : ConvexProcess m n)
    (uStar : Module.Dual ℝ (Fin m → ℝ)) (xStar : Module.Dual ℝ (Fin n → ℝ)) :
    xStar ∈ SetValuedOperator.inverse (adjoint A).toSetValued uStar ↔
      ∀ u x, x ∈ A.toSetValued u → uStar u ≥ xStar x :=
  mem_adjoint_iff A xStar uStar

private theorem mem_adjoint_inverse_iff {m n : ℕ} (A : ConvexProcess m n)
    (uStar : Module.Dual ℝ (Fin m → ℝ)) (xStar : Module.Dual ℝ (Fin n → ℝ)) :
    xStar ∈ (adjoint A.inverse).toSetValued uStar ↔
      ∀ u x, x ∈ A.toSetValued u → xStar x ≥ uStar u := by
  rw [mem_adjoint_iff, inverse_toSetValued]
  exact ⟨fun h u x hxu => h x u hxu, fun h x u hxu => h u x hxu⟩

private theorem linearLowerId_adjoint_fiber_counterexample :
    let A := linearLower (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
    let uStar : Module.Dual ℝ (Fin 1 → ℝ) := LinearMap.proj (0 : Fin 1)
    let xStar : Module.Dual ℝ (Fin 1 → ℝ) := 0
    xStar ∈ SetValuedOperator.inverse (adjoint A).toSetValued uStar ∧
      xStar ∉ (adjoint A.inverse).toSetValued uStar := by
  dsimp
  constructor
  · -- Every input in the graph is nonnegative, so its zeroth coordinate is nonnegative.
    rw [mem_inverse_adjoint_iff]
    intro u x hx
    rw [linearLower_toSetValued] at hx
    have hu : 0 ≤ u := hx.1
    simpa using hu 0
  · -- The graph point `(1, 0)` would require the opposite inequality `0 ≥ 1`.
    intro hmem
    rw [mem_adjoint_inverse_iff] at hmem
    let u : Fin 1 → ℝ := fun _ => 1
    let x : Fin 1 → ℝ := 0
    have hx : x ∈ (linearLower (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))).toSetValued u := by
      rw [linearLower_toSetValued]
      change 0 ≤ u ∧ x ≤ LinearMap.id u
      constructor <;> intro i <;> simp [u, x]
    have hineq : (0 : Module.Dual ℝ (Fin 1 → ℝ)) x ≥ (LinearMap.proj (0 : Fin 1)) u :=
      hmem u x hx
    norm_num [u, x] at hineq

private theorem linearLowerId_inverse_adjoint_ne :
    let A := linearLower (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
    SetValuedOperator.inverse (adjoint A).toSetValued ≠ (adjoint A.inverse).toSetValued := by
  dsimp
  intro hEq
  obtain ⟨hmem, hnot⟩ := linearLowerId_adjoint_fiber_counterexample
  exact hnot (hEq ▸ hmem)

/-- The inverse-adjoint identity with both adjoints taken in supremum input
orientation fails for some one-dimensional convex process. -/
theorem not_forall_inverse_adjoint_eq :
    ¬ ∀ A : ConvexProcess 1 1,
      SetValuedOperator.inverse (adjoint A).toSetValued = (adjoint A.inverse).toSetValued := by
  intro h
  exact linearLowerId_inverse_adjoint_ne (h _)

/-- If the fibers of a convex process are the singletons of a linear map, its
adjoint fibers are the singletons of that map's algebraic dual map. -/
theorem adjoint_eq_singleton_dualMap {m n : ℕ} (A : ConvexProcess m n) :
    ∀ (f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
      (∀ u, A.toSetValued u = ({f u} : Set (Fin n → ℝ))) →
        ∀ xStar,
          (adjoint A).toSetValued xStar =
            ({f.dualMap xStar} : Set (Module.Dual ℝ (Fin m → ℝ))) :=
  by
  intro f hA xStar
  ext uStar
  constructor
  · intro huStar
    -- On singleton fibers, the adjoint inequality first gives `uStar u ≥ xStar (f u)`.
    have hge : ∀ u, uStar u ≥ xStar (f u) := by
      intro u
      have hfu : f u ∈ A.toSetValued u := by
        simp [hA u]
      exact huStar u (f u) hfu
    -- Applying the same inequality to `-u` forces the reverse inequality.
    have hle : ∀ u, uStar u ≤ xStar (f u) := by
      intro u
      have hfneg : f (-u) ∈ A.toSetValued (-u) := by
        simp [hA (-u)]
      have hneg := huStar (-u) (f (-u)) hfneg
      have hneg' : -uStar u ≥ -(xStar (f u)) := by
        simpa using hneg
      linarith
    -- The two inequalities identify the dual functional with the usual algebraic adjoint.
    have heq : uStar = f.dualMap xStar := by
      exact DFunLike.ext _ _ (fun u => by
        rw [LinearMap.dualMap_apply]
        exact le_antisymm (hle u) (hge u))
    exact Set.mem_singleton_iff.mpr heq
  · intro huStar
    rcases Set.mem_singleton_iff.mp huStar with rfl
    intro u x hx
    -- Membership in a singleton fiber reduces the adjoint inequality to reflexivity.
    have hx' : x = f u := by
      simpa [hA u] using hx
    subst hx'
    simp

end ConvexProcess

/-- The Euclidean adjoint of a set-valued map for supremum input uses the usual dot
products on the two finite coordinate spaces. -/
def setValuedAdjointVec {m n : ℕ} (A : (Fin m → ℝ) → Set (Fin n → ℝ)) :
    (Fin n → ℝ) → Set (Fin m → ℝ) :=
  (ConvexProcess.OrientedSetValuedMap.adjointOfPairings .supremum A
    (fun uStar u => dotProduct u uStar) (fun xStar x => dotProduct x xStar)).toSetValued

/-- The Euclidean adjoint fiber comprises the vectors satisfying the pairing
inequality at every point of the map's graph. -/
theorem setValuedAdjointVec_apply {m n : ℕ} (A : (Fin m → ℝ) → Set (Fin n → ℝ))
    (xStar : Fin n → ℝ) :
    setValuedAdjointVec A xStar =
      {uStar | ∀ u x, x ∈ A u → dotProduct u uStar ≥ dotProduct x xStar} := rfl

namespace ConvexProcess

/-- The oriented coordinate adjoint compares dot products on the graph of a convex process. -/
def adjointCoordOriented {m n : ℕ} (o : ConvexSetOrientation) (A : ConvexProcess m n) :
    OrientedSetValuedMap (Fin n → ℝ) (Fin m → ℝ) :=
  OrientedSetValuedMap.adjointOfPairings o A.toSetValued
    (fun uStar u => dotProduct u uStar) (fun xStar x => dotProduct x xStar)

/-- A coordinate adjoint fiber is given by the oriented dot-product inequalities on
all primal graph points. -/
theorem mem_adjointCoordOriented_iff {m n : ℕ} (o : ConvexSetOrientation)
    (A : ConvexProcess m n) (xStar : Fin n → ℝ) (uStar : Fin m → ℝ) :
    uStar ∈ (adjointCoordOriented o A).toSetValued xStar ↔
      ∀ u x, x ∈ A.toSetValued u →
        match o with
        | .supremum => dotProduct x xStar ≤ dotProduct u uStar
        | .infimum => dotProduct u uStar ≤ dotProduct x xStar :=
  OrientedSetValuedMap.mem_adjointOfPairings_iff o A.toSetValued _ _ xStar uStar

/-- The coordinate adjoint has the opposite orientation from its input. -/
@[simp] theorem adjointCoordOriented_orientation {m n : ℕ} (o : ConvexSetOrientation)
    (A : ConvexProcess m n) :
    (adjointCoordOriented o A).orientation = o.opposite := rfl

/-- In supremum input orientation the coordinate adjoint has the usual Euclidean adjoint fibers. -/
theorem adjointCoordOriented_supremum_toSetValued {m n : ℕ} (A : ConvexProcess m n) :
    (adjointCoordOriented .supremum A).toSetValued = setValuedAdjointVec A.toSetValued :=
  rfl

/-- Switching from infimum to supremum adjoint membership negates both dual coordinates. -/
theorem mem_adjointCoordOriented_infimum_iff_neg {m n : ℕ} (A : ConvexProcess m n)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ) :
    uStar ∈ (adjointCoordOriented .infimum A).toSetValued xStar ↔
      -uStar ∈ (adjointCoordOriented .supremum A).toSetValued (-xStar) := by
  rw [mem_adjointCoordOriented_iff, mem_adjointCoordOriented_iff]
  simp only [dotProduct_neg, neg_le_neg_iff]

/-- Identifying coordinate vectors with algebraic dual vectors via the dot product
preserves membership in supremum-input adjoint fibers. -/
theorem mem_adjoint_dotProduct_iff {m n : ℕ} (A : ConvexProcess m n)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ) :
    dotProductEquiv ℝ (Fin m) uStar ∈
        (adjoint A).toSetValued (dotProductEquiv ℝ (Fin n) xStar) ↔
      uStar ∈ (adjointCoordOriented .supremum A).toSetValued xStar := by
  rw [mem_adjoint_iff, mem_adjointCoordOriented_iff]
  simp only [dotProductEquiv_apply_apply, dotProduct_comm uStar, dotProduct_comm xStar]

open scoped Pointwise

/-- For either orientation, the sum of two adjoint fibers is contained in the
adjoint fiber of the Minkowski sum of the processes at the same dual parameter. -/
theorem add_adjointCoordOriented_subset {m n : ℕ}
    (o : ConvexSetOrientation) (A₁ A₂ : ConvexProcess m n) (xStar : Fin n → ℝ) :
    ((adjointCoordOriented o A₁).toSetValued xStar +
        (adjointCoordOriented o A₂).toSetValued xStar) ⊆
      (adjointCoordOriented o (A₁.add A₂)).toSetValued xStar := by
  intro uStar huStar
  rcases Set.mem_add.1 huStar with ⟨uStar₁, huStar₁, uStar₂, huStar₂, rfl⟩
  rw [mem_adjointCoordOriented_iff] at huStar₁ huStar₂ ⊢
  intro u x hx
  rw [add_toSetValued] at hx
  rcases Set.mem_add.1 hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  cases o <;> simpa only [dotProduct_add, add_dotProduct] using
    add_le_add (huStar₁ u x₁ hx₁) (huStar₂ u x₂ hx₂)

/-- The graph of the coordinate adjoint is closed in either orientation. -/
theorem isClosed_graph_adjointCoordOriented {m n : ℕ} (o : ConvexSetOrientation)
    (A : ConvexProcess m n) :
    _root_.IsClosed (SetValuedOperator.graph (adjointCoordOriented o A).toSetValued) := by
  let halfspace (z : SetValuedOperator.graph A.toSetValued) :
      Set ((Fin n → ℝ) × (Fin m → ℝ)) :=
    {p | match o with
         | .supremum => dotProduct z.val.2 p.1 ≤ dotProduct z.val.1 p.2
         | .infimum => dotProduct z.val.1 p.2 ≤ dotProduct z.val.2 p.1}
  have hgraph : SetValuedOperator.graph (adjointCoordOriented o A).toSetValued =
      ⋂ z, halfspace z := by
    ext p
    change p.2 ∈ (adjointCoordOriented o A).toSetValued p.1 ↔ _
    rw [mem_adjointCoordOriented_iff, Set.mem_iInter]
    exact ⟨fun h z => h z.val.1 z.val.2 z.property, fun h u x hx => h ⟨(u, x), hx⟩⟩
  rw [hgraph]
  apply isClosed_iInter
  intro z
  have hX : Continuous (fun p : (Fin n → ℝ) × (Fin m → ℝ) => dotProduct z.val.2 p.1) :=
    continuous_const.dotProduct continuous_fst
  have hU : Continuous (fun p : (Fin n → ℝ) × (Fin m → ℝ) => dotProduct z.val.1 p.2) :=
    continuous_const.dotProduct continuous_snd
  cases o
  · exact isClosed_le hX hU
  · exact isClosed_le hU hX

/-- Every fiber of the coordinate adjoint is closed and convex in either orientation. -/
theorem adjointCoordOriented_fiber_closed_convex {m n : ℕ} (o : ConvexSetOrientation)
    (A : ConvexProcess m n) (xStar : Fin n → ℝ) :
    _root_.IsClosed ((adjointCoordOriented o A).toSetValued xStar) ∧
      Convex ℝ ((adjointCoordOriented o A).toSetValued xStar) := by
  refine ⟨(isClosed_graph_adjointCoordOriented o A).preimage
    (continuous_const.prodMk continuous_id), ?_⟩
  let halfspace (z : SetValuedOperator.graph A.toSetValued) : Set (Fin m → ℝ) :=
    {uStar | match o with
             | .supremum => dotProduct z.val.2 xStar ≤ dotProduct z.val.1 uStar
             | .infimum => dotProduct z.val.1 uStar ≤ dotProduct z.val.2 xStar}
  have hfiber : (adjointCoordOriented o A).toSetValued xStar = ⋂ z, halfspace z := by
    ext uStar
    rw [mem_adjointCoordOriented_iff, Set.mem_iInter]
    exact ⟨fun h z => h z.val.1 z.val.2 z.property, fun h u x hx => h ⟨(u, x), hx⟩⟩
  rw [hfiber]
  apply convex_iInter
  intro z
  have hlin : IsLinearMap ℝ (dotProduct z.val.1) :=
    ⟨fun a b => dotProduct_add _ a b, fun c a => dotProduct_smul c _ a⟩
  cases o
  · exact convex_halfSpace_ge hlin _
  · exact convex_halfSpace_le hlin _

/-- Bundle the oriented coordinate adjoint as a convex process. -/
def adjointCoordProcess {m n : ℕ} (o : ConvexSetOrientation) (A : ConvexProcess m n) :
    ConvexProcess n m := by
  let B := (adjointCoordOriented o A).toSetValued
  let C : ConvexCone ℝ ((Fin n → ℝ) × (Fin m → ℝ)) :=
    { carrier := SetValuedOperator.graph B
      smul_mem' := by
        intro r hr p hp
        change p.2 ∈ B p.1 at hp
        change r • p.2 ∈ B (r • p.1)
        rw [mem_adjointCoordOriented_iff] at hp ⊢
        intro u x hx
        have h := hp u x hx
        cases o <;> simp only [dotProduct_smul] <;> exact mul_le_mul_of_nonneg_left h hr.le
      add_mem' := by
        intro p hp q hq
        change p.2 ∈ B p.1 at hp
        change q.2 ∈ B q.1 at hq
        change p.2 + q.2 ∈ B (p.1 + q.1)
        rw [mem_adjointCoordOriented_iff] at hp hq ⊢
        intro u x hx
        have h₁ := hp u x hx
        have h₂ := hq u x hx
        cases o <;> simp only [dotProduct_add] <;> exact add_le_add h₁ h₂ }
  refine ofGraphCone B C rfl ?_
  change (0 : Fin m → ℝ) ∈ (adjointCoordOriented o A).toSetValued 0
  rw [mem_adjointCoordOriented_iff]
  intro u x hx
  cases o <;> simp

/-- The bundled coordinate adjoint has the same fibers as the paired adjoint. -/
@[simp] theorem adjointCoordProcess_toSetValued {m n : ℕ} (o : ConvexSetOrientation)
    (A : ConvexProcess m n) :
    (adjointCoordProcess o A).toSetValued = (adjointCoordOriented o A).toSetValued := rfl

/-- Positive output scaling of a convex process scales each coordinate adjoint fiber. -/
theorem mem_adjointCoordOriented_smul_iff {m n : ℕ} (o : ConvexSetOrientation)
    (A : ConvexProcess m n) (r : ℝ) (hr : 0 < r) (q : Fin n → ℝ) (p : Fin m → ℝ) :
    p ∈ (adjointCoordOriented o (A.smul r)).toSetValued q ↔
      p ∈ r • (adjointCoordOriented o A).toSetValued q := by
  constructor
  · intro hp
    refine Set.mem_smul_set.mpr ⟨r⁻¹ • p, ?_, by simp [smul_smul, hr.ne']⟩
    rw [mem_adjointCoordOriented_iff] at hp ⊢
    intro u x hx
    have hx' : r • x ∈ (A.smul r).toSetValued u := Set.mem_smul_set.mpr ⟨x, hx, rfl⟩
    have h := hp u (r • x) hx'
    cases o with
    | supremum =>
      simp only [dotProduct_smul, smul_eq_mul]
      exact (le_inv_mul_iff₀ hr).2 (by simpa only [smul_dotProduct, smul_eq_mul] using h)
    | infimum =>
      simp only [dotProduct_smul, smul_eq_mul]
      exact (inv_mul_le_iff₀ hr).2 (by simpa only [smul_dotProduct, smul_eq_mul] using h)
  · intro hp
    obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.mp hp
    rw [mem_adjointCoordOriented_iff] at hv ⊢
    intro u x hx
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp
      (show x ∈ r • A.toSetValued u from hx)
    have h := hv u y hy
    cases o <;> rw [smul_dotProduct, dotProduct_smul] <;>
      exact mul_le_mul_of_nonneg_left h hr.le

/-- The coordinate adjoint fiber of a positively scaled process is the scaled adjoint fiber. -/
theorem adjointCoordOriented_smul_apply {m n : ℕ} (o : ConvexSetOrientation)
    (A : ConvexProcess m n) (r : ℝ) (hr : 0 < r) (q : Fin n → ℝ) :
    (adjointCoordOriented o (A.smul r)).toSetValued q =
      r • (adjointCoordOriented o A).toSetValued q :=
  Set.ext (mem_adjointCoordOriented_smul_iff o A r hr q)

/-- Positive output scaling commutes with the coordinate adjoint as a set-valued map. -/
theorem adjointCoordOriented_smul {m n : ℕ} (o : ConvexSetOrientation)
    (A : ConvexProcess m n) (r : ℝ) (hr : 0 < r) :
    (adjointCoordOriented o (A.smul r)).toSetValued =
      fun q ↦ r • (adjointCoordOriented o A).toSetValued q :=
  funext (adjointCoordOriented_smul_apply o A r hr)

end ConvexProcess

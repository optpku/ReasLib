/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.Real

/-!
# Coordinate boxes with extended-real bounds

`Box[ℓ,u]` consists of real vectors whose coordinates lie between the
corresponding extended-real endpoints. Every such box is closed, and real
endpoints recover the pointwise closed interval. In Euclidean coordinates,
symmetric boxes can be described by absolute-value bounds with extended
nonnegative half-widths. This description gives closedness and convexity.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapters 1 and 6.
-/

@[expose] public section

variable {ι : Type*}

/-- The coordinate box in `ι → ℝ` with extended-real lower and upper bounds. -/
public def box (ℓ u : ι → EReal) : Set (ι → ℝ) :=
  {x | ∀ i, ℓ i ≤ (x i : EReal) ∧ (x i : EReal) ≤ u i}

notation "Box[" ℓ "," u "]" => box ℓ u

/-- A point lies in `Box[ℓ,u]` exactly when each coordinate lies between the corresponding
extended-real lower and upper bounds. -/
@[simp] public theorem mem_box_iff {ℓ u : ι → EReal} {x : ι → ℝ} :
    x ∈ Box[ℓ,u] ↔ ∀ i, ℓ i ≤ (x i : EReal) ∧ (x i : EReal) ≤ u i :=
  Iff.rfl

/-- The coordinate box `Box[ℓ,u]` is closed in the product coordinate space `ι → ℝ`. -/
public theorem isClosed_box (ℓ u : ι → EReal) : IsClosed (Box[ℓ,u] : Set (ι → ℝ)) := by
  let s : ι → Set ℝ := fun i ↦ ((fun x : ℝ ↦ (x : EReal)) ⁻¹' Set.Icc (ℓ i) (u i))
  have hs : ∀ i, IsClosed (s i) := by
    intro i
    exact (isClosed_Icc : IsClosed (Set.Icc (ℓ i) (u i))).preimage continuous_coe_real_ereal
  have hbox : (Box[ℓ,u] : Set (ι → ℝ)) = Set.pi Set.univ s := by
    ext x
    simp [s, mem_box_iff]
  rw [hbox]
  exact isClosed_set_pi fun i _ ↦ hs i

/-- A nonempty coordinate box remains nonempty after pullback along `ofLp` to the
Euclidean coordinate space, for an arbitrary index type. -/
lemma preimage_box_nonempty_of_box_nonempty (l u : ι → EReal)
    (hbox : (Box[l,u] : Set (ι → ℝ)).Nonempty) :
    (((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' Box[l,u]) : Set (EuclideanSpace ℝ ι)).Nonempty := by
  rcases hbox with ⟨z, hz⟩
  -- The witness `toLp 2 z` maps back to the original feasible box point `z`.
  refine ⟨WithLp.toLp 2 z, ?_⟩
  simpa [WithLp.ofLp_toLp] using hz

/-- With real endpoints, `Box[ℓ,u]` agrees with the pointwise interval `Set.Icc ℓ u`. -/
public theorem box_eq_Icc (ℓ u : ι → ℝ) :
    Box[(fun i ↦ (ℓ i : EReal)), fun i ↦ (u i : EReal)] = Set.Icc ℓ u := by
  ext x
  simp [Set.mem_Icc, Pi.le_def, forall_and]

/-- Symmetric extended-real bounds on a real number are equivalent to an absolute-value bound
with an extended nonnegative radius. -/
theorem mem_symmetricInterval_iff
    (a : ENNReal) (t : ℝ) :
    (-((a : EReal)) ≤ (t : EReal) ∧ (t : EReal) ≤ (a : EReal)) ↔ ENNReal.ofReal |t| ≤ a := by
  by_cases ha : a = ⊤
  · simp [ha]
  · lift a to NNReal using ha with a
    have hleft : (-((a : NNReal) : EReal) ≤ (t : EReal)) ↔ (-(a : ℝ) ≤ t) := by
      change (((-(a : ℝ)) : EReal) ≤ (t : EReal)) ↔ (-(a : ℝ) ≤ t)
      exact EReal.coe_le_coe_iff
    have hright : ((t : EReal) ≤ ((a : NNReal) : EReal)) ↔ t ≤ (a : ℝ) := by
      change ((t : EReal) ≤ ((a : ℝ) : EReal)) ↔ t ≤ (a : ℝ)
      exact EReal.coe_le_coe_iff
    simp [hleft, hright, abs_le]

/-- Membership in a symmetric coordinate box is equivalent to coordinatewise absolute-value
bounds with extended nonnegative half-widths. -/
theorem mem_symmetricBox_iff (α : ι → ENNReal) (x : (EuclideanSpace ℝ ι)) :
    x ∈
        ((WithLp.equiv (2 : ENNReal) (ι → ℝ)) ⁻¹'
          Box[fun i ↦ -((α i : EReal)), fun i ↦ (α i : EReal)] : Set (EuclideanSpace ℝ ι)) ↔
      ∀ i, ENNReal.ofReal |x i| ≤ α i := by
  change
    (∀ i, -((α i : EReal)) ≤ (x i : EReal) ∧ (x i : EReal) ≤ (α i : EReal)) ↔
      ∀ i, ENNReal.ofReal |x i| ≤ α i
  constructor
  · intro hx i
    exact (mem_symmetricInterval_iff (α i) (x i)).1 (hx i)
  · intro hx i
    exact (mem_symmetricInterval_iff (α i) (x i)).2 (hx i)

/-- The scalar absolute-value sublevel with an extended nonnegative radius is closed. -/
theorem isClosed_scalar_abs_le_ennreal
    (a : ENNReal) :
    IsClosed {t : ℝ | ENNReal.ofReal |t| ≤ a} := by
  -- The scalar box is the preimage of the closed lower interval `(-∞, a]`.
  simpa using!
    (isClosed_Iic.preimage
      (ENNReal.continuous_ofReal.comp
        (continuous_norm : Continuous fun t : ℝ => ‖t‖)))

/-- The scalar absolute-value sublevel with an extended nonnegative radius is convex. -/
theorem convex_scalar_abs_le_ennreal
    (a : ENNReal) :
    Convex ℝ {t : ℝ | ENNReal.ofReal |t| ≤ a} := by
  by_cases ha : a = ⊤
  · -- At `a = ∞`, the scalar constraint is vacuous.
    simpa [ha] using (convex_univ : Convex ℝ (Set.univ : Set ℝ))
  · -- For finite `a`, the scalar box is the interval `[-a, a]`.
    lift a to NNReal using ha with a
    simpa [abs_le] using!
      (convex_Icc (-(a : ℝ)) (a : ℝ) :
        Convex ℝ (Set.Icc (-(a : ℝ)) (a : ℝ)))

/-- A symmetric coordinate box with extended nonnegative half-widths is closed. -/
theorem isClosed_symmetric_abs_box
    (α : ι → ENNReal) :
    IsClosed {x : (EuclideanSpace ℝ ι) | ∀ i, ENNReal.ofReal |x i| ≤ α i} := by
  -- Each coordinate slice is closed by continuity of the evaluation map.
  have hcoord : ∀ i, IsClosed {x : (EuclideanSpace ℝ ι) | ENNReal.ofReal |x i| ≤ α i} := by
    intro i
    simpa using
      (isClosed_scalar_abs_le_ennreal (α i)).preimage
        (PiLp.continuous_apply (2 : ENNReal) (fun _ ↦ ℝ) i)
  -- The full box is the intersection of the coordinate slices.
  simpa [Set.ofPred_forall] using (isClosed_iInter hcoord)

/-- A symmetric coordinate box with extended nonnegative half-widths is convex. -/
theorem convex_symmetric_abs_box
    (α : ι → ENNReal) :
    Convex ℝ {x : (EuclideanSpace ℝ ι) | ∀ i, ENNReal.ofReal |x i| ≤ α i} := by
  -- Convexity is checked coordinatewise using the scalar box lemma.
  intro x hx y hy a b ha hb hab i
  exact (convex_scalar_abs_le_ennreal (α i)) (hx i) (hy i) ha hb hab

end

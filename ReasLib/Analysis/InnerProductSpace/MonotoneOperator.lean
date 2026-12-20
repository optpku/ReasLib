/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang, Yifan Bai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Order.Defs.Unbundled
public import ReasLib.Analysis.SetValuedOperator
public import ReasLib.Topology.MetricSpace.Projection
public import Mathlib.Data.List.TFAE
import Mathlib.Algebra.Order.Monovary
import Mathlib.Tactic.TFAE
import ReasLib.Analysis.InnerProductSpace.NormAlongLine
import ReasLib.Analysis.InnerProductSpace.NormSquare
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Monotone maps and set-valued operators

Monotonicity on a subset of a real inner product space means that the inner
product of an input difference with the corresponding output difference is
nonnegative. Strict monotonicity requires positivity for distinct inputs.
Strong monotonicity bounds the pairing below by a positive multiple of the
squared input distance, which is equivalent to monotonicity after subtracting
that multiple of the identity.

For a set-valued operator, the pairing is tested on all pairs of graph points.
Equivalent tests use an accretive norm inequality or compare the crossed and
uncrossed sums of four squared distances. The latter shows that the set-valued
nearest-point projector onto any set is monotone. Maximality is characterized
by membership of every point monotonically related to the graph, and the
values of a maximal monotone operator are closed and convex.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 1.
* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 20.
-/

@[expose] public section

open scoped InnerProductSpace SetRel

universe u

section PointwiseMonotonicity

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Set E} {D₀ : Set D}

/-- A mapping `F : D → E` is monotone on `D₀ : Set D` when
`⟪F x - F y, (x : E) - y⟫_ℝ ≥ 0` for every `x, y ∈ D₀`. -/
def InnerMonotoneOn (F : D → E) (D₀ : Set D) : Prop :=
  ∀ ⦃x y : D⦄, x ∈ D₀ → y ∈ D₀ → ⟪F x - F y, (x : E) - y⟫_ℝ ≥ 0

/-- Monotonicity on `D₀` is equivalent to nonnegativity of the increment pairing
for any two points of `D₀`. -/
@[simp] theorem innerMonotoneOn_iff (F : D → E) (D₀ : Set D) :
    InnerMonotoneOn F D₀ ↔
      ∀ ⦃x y : D⦄, x ∈ D₀ → y ∈ D₀ → ⟪F x - F y, (x : E) - y⟫_ℝ ≥ 0 :=
  Iff.rfl

/-- Subtracting `c` times the identity from `F` gives a monotone map on `D₀` exactly
when the increment pairing of `F` is bounded below by `c` times the squared input distance. -/
theorem innerMonotoneOn_sub_smul_iff (F : D → E) (D₀ : Set D) (c : ℝ) :
    InnerMonotoneOn (fun x : D ↦ F x - c • (x : E)) D₀ ↔
      ∀ ⦃x y : D⦄, x ∈ D₀ → y ∈ D₀ →
        c * ‖(x : E) - y‖ ^ 2 ≤ ⟪F x - F y, (x : E) - y⟫_ℝ := by
  have hpair (x y : D) :
      ⟪(F x - c • (x : E)) - (F y - c • (y : E)), (x : E) - y⟫_ℝ =
        ⟪F x - F y, (x : E) - y⟫_ℝ - c * ‖(x : E) - y‖ ^ 2 := by
    have hsub : (F x - c • (x : E)) - (F y - c • (y : E)) =
        (F x - F y) - c • ((x : E) - y) := by
      rw [smul_sub]
      abel
    rw [hsub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [innerMonotoneOn_iff, hpair, sub_nonneg]

/-- A mapping `F : D → E` is strictly monotone on
`D₀ : Set D` when `⟪F x - F y, (x : E) - y⟫_ℝ > 0` for every distinct
`x, y ∈ D₀`. -/
def InnerStrictMonotoneOn (F : D → E) (D₀ : Set D) : Prop :=
  ∀ ⦃x y : D⦄, x ∈ D₀ → y ∈ D₀ → x ≠ y → ⟪F x - F y, (x : E) - y⟫_ℝ > 0

/-- Strict monotonicity on `D₀` is equivalent to positivity of the increment pairing
for distinct points of `D₀`. -/
@[simp] theorem innerStrictMonotoneOn_iff (F : D → E) (D₀ : Set D) :
    InnerStrictMonotoneOn F D₀ ↔
      ∀ ⦃x y : D⦄, x ∈ D₀ → y ∈ D₀ → x ≠ y →
        ⟪F x - F y, (x : E) - y⟫_ℝ > 0 :=
  Iff.rfl

/-- A mapping `F : D → E` is uniformly, equivalently strongly,
monotone on `D₀ : Set D` when there exists `c > 0` such that
`⟪F x - F y, (x : E) - y⟫_ℝ ≥ c * ‖(x : E) - y‖ ^ 2` for every
`x, y ∈ D₀`. -/
def InnerStrongMonotoneOn (F : D → E) (D₀ : Set D) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ ⦃x y : D⦄, x ∈ D₀ → y ∈ D₀ →
      ⟪F x - F y, (x : E) - y⟫_ℝ ≥ c * ‖(x : E) - y‖ ^ (2 : ℕ)

/-- Strong monotonicity on `D₀` implies monotonicity on `D₀`. -/
theorem InnerStrongMonotoneOn.innerMonotoneOn
    (hF : InnerStrongMonotoneOn F D₀) :
    InnerMonotoneOn F D₀ := by
  rcases hF with ⟨c, hc, hF⟩
  intro x y hx hy
  exact le_trans (mul_nonneg hc.le (sq_nonneg ‖(x : E) - y‖)) (hF hx hy)

/-- Strong monotonicity on `D₀` is equivalent to a uniform lower bound on the increment
pairing by a positive multiple of the squared input displacement. -/
@[simp] theorem innerStrongMonotoneOn_iff (F : D → E) (D₀ : Set D) :
    InnerStrongMonotoneOn F D₀ ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ ⦃x y : D⦄, x ∈ D₀ → y ∈ D₀ →
          ⟪F x - F y, (x : E) - y⟫_ℝ ≥ c * ‖(x : E) - y‖ ^ (2 : ℕ) :=
  Iff.rfl

end PointwiseMonotonicity

namespace SetRel

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A relation on a real inner product space is monotone when the inner product of the
input and output differences of any two related pairs is nonnegative. -/
def IsMonotone (M : SetRel H H) : Prop :=
  ∀ ⦃x u y v : H⦄, x ~[M] u → y ~[M] v → 0 ≤ ⟪x - y, u - v⟫_ℝ

/-- A relation is monotone exactly when every pair of related points satisfies the
inner-product monotonicity inequality. -/
theorem isMonotone_iff (M : SetRel H H) :
    M.IsMonotone ↔ ∀ ⦃x u y v : H⦄, x ~[M] u → y ~[M] v → 0 ≤ ⟪x - y, u - v⟫_ℝ :=
  Iff.rfl

end SetRel

namespace SetValuedOperator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A set-valued operator on a real inner product space is monotone when any two
points `(x, u)` and `(y, v)` of its graph satisfy `0 ≤ ⟪x - y, u - v⟫_ℝ`. -/
abbrev IsMonotone (A : SetValuedOperator H H) : Prop :=
  A.graph.IsMonotone

/-- A set-valued operator is monotone exactly when every `u ∈ A x` and `v ∈ A y`
satisfy `0 ≤ ⟪x - y, u - v⟫_ℝ`. -/
theorem isMonotone_iff (A : SetValuedOperator H H) :
    A.IsMonotone ↔
      ∀ ⦃x u y v : H⦄, u ∈ A x → v ∈ A y → 0 ≤ ⟪x - y, u - v⟫_ℝ :=
  Iff.rfl

/-- For a maximally monotone set-valued operator `A`, a pair `(x, u)` lies in its graph exactly
when it is monotonically related to every graph point of `A`. -/
theorem Maximal.mem_iff
    {A : SetValuedOperator H H} (hA : Maximal IsMonotone A) (x u : H) :
    u ∈ A x ↔ ∀ ⦃y v : H⦄, v ∈ A y → 0 ≤ ⟪x - y, u - v⟫_ℝ := by
  constructor
  · intro hxu y v hv
    exact (isMonotone_iff A).1 hA.1 hxu hv
  · intro hxu
    classical
    let B : SetValuedOperator H H :=
      fun y ↦ if y = x then insert u (A x) else A y
    have hAB : A ≤ B := by
      intro y v hv
      by_cases hy : y = x
      · subst y
        simpa only [B, ite_eq_left rfl] using Set.mem_insert_of_mem u hv
      · simp [B, hy, hv]
    have hBmono : B.IsMonotone := by
      rw [isMonotone_iff]
      intro y v z w hv hw
      by_cases hy : y = x
      · subst y
        by_cases hz : z = x
        · subst z
          simp
        · have hv' : v = u ∨ v ∈ A x := by
            simpa [B] using hv
          have hw' : w ∈ A z := by
            simpa [B, hz] using hw
          rcases hv' with rfl | hvA
          · simpa using hxu hw'
          · exact (isMonotone_iff A).1 hA.1 hvA hw'
      · by_cases hz : z = x
        · subst z
          have hv' : v ∈ A y := by
            simpa [B, hy] using hv
          have hw' : w = u ∨ w ∈ A x := by
            simpa [B] using hw
          rcases hw' with hwu | hwA
          · subst w
            have hswap : ⟪-(x - y), -(u - v)⟫_ℝ = ⟪x - y, u - v⟫_ℝ := by
              exact inner_neg_neg _ _
            rw [← neg_sub x y, ← neg_sub u v, hswap]
            exact hxu hv'
          · exact (isMonotone_iff A).1 hA.1 hv' hwA
        · have hv' : v ∈ A y := by
            simpa [B, hy] using hv
          have hw' : w ∈ A z := by
            simpa [B, hz] using hw
          exact (isMonotone_iff A).1 hA.1 hv' hw'
    have huB : u ∈ B x := by
      simpa only [B, ite_eq_left rfl] using Set.mem_insert u (A x)
    exact (hA.2 hBmono hAB x) huB

/-- The value of a maximally monotone operator at `x` is the intersection of the affine
halfspaces in the value variable cut out by all graph points `(y, v)`. The graph membership
criterion gives this description at every `x`. -/
private theorem value_eq_iInter_halfspaces
    {A : SetValuedOperator H H} (hA : Maximal IsMonotone A) (x : H) :
    A x = ⋂ y : H, ⋂ v : H, ⋂ _ : v ∈ A y, {w : H | 0 ≤ ⟪x - y, w - v⟫_ℝ} := by
  ext u
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro hu y v hv
    exact (Maximal.mem_iff hA x u).1 hu (y := y) (v := v) hv
  · intro hu
    exact (Maximal.mem_iff hA x u).2 fun {y v} hv ↦ hu y v hv

-- Proof sketch: use the halfspace description above. Each set `{u | 0 ≤ ⟪x - y, u - v⟫_ℝ}` is a
-- closed affine halfspace because `u ↦ ⟪x - y, u - v⟫_ℝ` is continuous, and arbitrary
-- intersections of closed sets are closed.
/-- Every value `A x` of a maximally monotone operator on a real inner product space is closed. -/
theorem Maximal.value_isClosed
    {A : SetValuedOperator H H} (hA : Maximal IsMonotone A) (x : H) :
    IsClosed (A x) := by
  rw [value_eq_iInter_halfspaces hA x]
  refine isClosed_iInter fun y ↦ isClosed_iInter fun v ↦ isClosed_iInter fun hv ↦ ?_
  have hclosed :
      IsClosed {w : H | 0 ≤ ⟪x - y, w⟫_ℝ - ⟪x - y, v⟫_ℝ} := by
    simpa using
      isClosed_le
        (continuous_const : Continuous fun _ : H ↦ (0 : ℝ))
        (((continuous_const : Continuous fun _ : H ↦ x - y).inner continuous_id).sub
          (continuous_const : Continuous fun _ : H ↦ ⟪x - y, v⟫_ℝ))
  simpa [inner_sub_right] using hclosed

-- Proof sketch: use the same halfspace description of `A x` furnished by maximal monotonicity.
-- Each set `{u | 0 ≤ ⟪x - y, u - v⟫_ℝ}` is convex because it is an affine halfspace, and arbitrary
-- intersections of convex sets are convex.
/-- Every value `A x` of a maximally monotone operator on a real inner product space is convex
over `ℝ`. -/
theorem Maximal.value_convex
    {A : SetValuedOperator H H} (hA : Maximal IsMonotone A) (x : H) :
    Convex ℝ (A x) := by
  rw [value_eq_iInter_halfspaces hA x]
  refine convex_iInter fun y ↦ convex_iInter fun v ↦ convex_iInter fun hv ↦ ?_
  change Convex ℝ {w : H | 0 ≤ (innerₛₗ ℝ (x - y)) (w - v)}
  let T : Set H := {w : H | 0 ≤ (innerₛₗ ℝ (x - y)) w}
  have hT : Convex ℝ T := by
    simpa [T] using
      (convex_halfSpace_ge (LinearMap.isLinear (innerₛₗ ℝ (x - y))) (0 : ℝ))
  simpa [T, sub_eq_add_neg] using hT.translate_preimage_left (-v)

/-- A set-valued operator is maximal among monotone extensions exactly when, for every pair
`(x, u)`, graph membership is equivalent to being monotonically related to every graph point. -/
theorem maximal_iff_mem_iff (A : SetValuedOperator H H) :
    Maximal IsMonotone A ↔
      ∀ x u : H, u ∈ A x ↔ ∀ ⦃y v : H⦄, v ∈ A y → 0 ≤ ⟪x - y, u - v⟫_ℝ := by
  constructor
  · intro hA x u
    exact SetValuedOperator.Maximal.mem_iff hA x u
  · intro hA
    have hmem : ∀ x u : H,
        u ∈ A x ↔ ∀ ⦃y v : H⦄, v ∈ A y → 0 ≤ ⟪x - y, u - v⟫_ℝ := @hA
    constructor
    · rw [isMonotone_iff]
      intro x u y v hxu hyv
      exact (hmem x u).1 hxu hyv
    · intro B hB hAB x u huB
      exact (hmem x u).2 fun {y v} hvA ↦
        (isMonotone_iff B).1 hB huB (hAB y hvA)

/-- The singleton-valued operator attached to a map on a subset is monotone exactly when the map
itself satisfies the pointwise monotonicity inequality on that subset. -/
theorem ofFunction_isMonotone_iff {D : Set H} {T : D → H} :
    (ofFunction D T).IsMonotone ↔ ∀ x y : D, 0 ≤ ⟪(x : H) - y, T x - T y⟫_ℝ := by
  rw [isMonotone_iff]
  constructor
  · intro h x y
    have hx : T x ∈ ofFunction D T x := by
      simp [ofFunction_apply_of_mem D T x.2]
    have hy : T y ∈ ofFunction D T y := by
      simp [ofFunction_apply_of_mem D T y.2]
    simpa using h hx hy
  · intro h x u y v hu hv
    rcases hu with ⟨hx, rfl⟩
    rcases hv with ⟨hy, rfl⟩
    simpa using h ⟨x, hx⟩ ⟨y, hy⟩

/-- The singleton-valued operator of a map `F : D → H` is monotone exactly when
`F` is pointwise monotone on its entire subtype domain. -/
theorem ofFunction_isMonotone_iff_innerMonotoneOn {D : Set H} {F : D → H} :
    (ofFunction D F).IsMonotone ↔ InnerMonotoneOn F Set.univ := by
  rw [ofFunction_isMonotone_iff, innerMonotoneOn_iff]
  constructor
  · intro h x y _ _
    simpa only [real_inner_comm (F x - F y) ((x : H) - y)] using h x y
  · intro h x y
    simpa only [real_inner_comm ((x : H) - y) (F x - F y)] using
      h (Set.mem_univ x) (Set.mem_univ y)

/-- The singleton-valued operator attached to a nondecreasing function on a subset of
`ℝ` is monotone in the real inner-product sense. -/
theorem ofFunction_isMonotone_of_monotone (D : Set ℝ) (A : D → ℝ) (hA : Monotone A) :
    (ofFunction D A).IsMonotone := by
  apply ofFunction_isMonotone_iff.2
  intro x y
  have hMonovary : Monovary ((↑) : D → ℝ) A := (Subtype.mono_coe D).monovary hA
  rw [show ⟪(x : ℝ) - y, A x - A y⟫_ℝ = ((x : ℝ) - y) * (A x - A y) by
    simpa [conj_trivial] using (RCLike.inner_apply' ((x : ℝ) - y) (A x - A y))]
  exact hMonovary.sub_mul_sub_nonneg y x

/-- A set-valued operator is monotone exactly when every graph pair satisfies the accretive
norm inequality `‖x - y + α • (u - v)‖ ≥ ‖x - y‖` for all `α ∈ [0,1]`. -/
theorem isMonotone_iff_accretive (A : SetValuedOperator H H) :
    A.IsMonotone ↔
      ∀ ⦃x u y v : H⦄, u ∈ A x → v ∈ A y →
        ∀ α : Set.Icc (0 : ℝ) 1, ‖x - y + (α : ℝ) • (u - v)‖ ≥ ‖x - y‖ := by
  rw [isMonotone_iff]
  have hline (x u y v : H) :
      0 ≤ ⟪x - y, u - v⟫_ℝ ↔
        ∀ α : Set.Icc (0 : ℝ) 1, ‖x - y‖ ≤ ‖x - y + (α : ℝ) • (u - v)‖ := by
    simpa only [← neg_sub u v, inner_neg_right, neg_nonpos, smul_neg, sub_neg_eq_add] using
      InnerProductSpace.inner_nonpos_iff_norm_le_sub_smul_unitInterval (x - y) (v - u)
  constructor
  · intro h x u y v hu hv
    exact (hline x u y v).mp (h hu hv)
  · intro h x u y v hu hv
    exact (hline x u y v).mpr (h hu hv)

/-- A set-valued operator is monotone exactly when every two graph points satisfy the four-point
squared-norm inequality, with the crossed sum at least the uncrossed sum. -/
theorem isMonotone_iff_four_point_sq_norm (A : SetValuedOperator H H) :
    A.IsMonotone ↔
      ∀ ⦃x u y v : H⦄, u ∈ A x → v ∈ A y →
        ‖y - u‖ ^ 2 + ‖x - v‖ ^ 2 ≥ ‖x - u‖ ^ 2 + ‖y - v‖ ^ 2 := by
  rw [isMonotone_iff]
  constructor
  · intro h x u y v hu hv
    exact (four_point_sq_norm_inequality_iff_inner_nonneg x u y v).mp (h hu hv)
  · intro h x u y v hu hv
    exact (four_point_sq_norm_inequality_iff_inner_nonneg x u y v).mpr (h hu hv)

/-- The set-valued nearest-point projector onto any subset of a real inner product space
is monotone. -/
theorem isMonotone_setValuedProjector (C : Set H) :
    (setValuedProjector C).IsMonotone := by
  rw [isMonotone_iff_four_point_sq_norm]
  intro x u y v hu hv
  rcases mem_setValuedProjector_iff.mp hu with ⟨huC, hu_dist⟩
  rcases mem_setValuedProjector_iff.mp hv with ⟨hvC, hv_dist⟩
  have hxu : ‖x - u‖ ≤ ‖x - v‖ := by
    have hdist : dist x u ≤ dist x v := by
      rw [hu_dist]
      exact Metric.infDist_le_dist_of_mem hvC
    simpa [dist_eq_norm] using hdist
  have hyv : ‖y - v‖ ≤ ‖y - u‖ := by
    have hdist : dist y v ≤ dist y u := by
      rw [hv_dist]
      exact Metric.infDist_le_dist_of_mem huC
    simpa [dist_eq_norm] using hdist
  have hxu_sq : ‖x - u‖ ^ 2 ≤ ‖x - v‖ ^ 2 := by
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hxu
  have hyv_sq : ‖y - v‖ ^ 2 ≤ ‖y - u‖ ^ 2 := by
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hyv
  simpa [add_comm, add_left_comm, add_assoc] using add_le_add hxu_sq hyv_sq

/-- For a set-valued operator on a real inner product space, the following are equivalent:
the graph satisfies the inner-product monotonicity inequality, every graph pair satisfies the
accretive norm inequality for all scalars in `[0,1]`, and every graph pair satisfies the
four-point squared-norm inequality. -/
theorem monotone_accretive_four_point_tfae (A : SetValuedOperator H H) :
    List.TFAE
      [A.IsMonotone,
        (∀ ⦃x u y v : H⦄, u ∈ A x → v ∈ A y →
          ∀ α : Set.Icc (0 : ℝ) 1, ‖x - y + (α : ℝ) • (u - v)‖ ≥ ‖x - y‖),
        (∀ ⦃x u y v : H⦄, u ∈ A x → v ∈ A y →
          ‖y - u‖ ^ 2 + ‖x - v‖ ^ 2 ≥ ‖x - u‖ ^ 2 + ‖y - v‖ ^ 2)] := by
  tfae_have 1 ↔ 2 := isMonotone_iff_accretive A
  tfae_have 1 ↔ 3 := isMonotone_iff_four_point_sq_norm A
  tfae_finish

end SetValuedOperator

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Order.Defs.Unbundled
public import ReasLib.Analysis.SetValuedOperator
import Mathlib.Algebra.Order.Monovary
import Mathlib.Analysis.InnerProductSpace.Continuous

@[expose] public section

open scoped InnerProductSpace SetRel

universe u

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
        simpa only [B, if_pos rfl] using Set.mem_insert_of_mem u hv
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
      simpa only [B, if_pos rfl] using Set.mem_insert u (A x)
    exact (hA.2 hBmono hAB x) huB

/-- The value of a maximally monotone operator at `x` is the intersection of the affine
halfspaces in the value variable cut out by all graph points `(y, v)`. The graph membership
criterion gives this description at every `x`. -/
private theorem value_eq_iInter_halfspaces
    {A : SetValuedOperator H H} (hA : Maximal IsMonotone A) (x : H) :
    A x = ⋂ y : H, ⋂ v : H, ⋂ _ : v ∈ A y, {w : H | 0 ≤ ⟪x - y, w - v⟫_ℝ} := by
  ext u
  simp only [Set.mem_iInter, Set.mem_setOf_eq]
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

end SetValuedOperator

module

public import ReasLib.Optimization.IntegerProgramming.OneStepFlow
public import ReasLib.Optimization.IntegerProgramming.OrderedFlowCoverLifting
import all ReasLib.Optimization.IntegerProgramming.Lifting
import Mathlib.Tactic.Linarith

public section

noncomputable section

/-- The candidate values for updating `f_i` at `z` are its values at shifted arguments
`z + p.2 0` in `[0, b]`, less the affine lifting cost of the feasible one-step flow pair `p`. -/
@[expose] def flow_cover_recursive_lifting_step_values
    (b a_i : ℝ) (f_i : ℝ → ℝ) (α_i β_i z : ℝ) : Set ℝ :=
  {v | ∃ p : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      p ∈ one_step_flow_set a_i ∧
        z + p.2 0 ∈ Set.Icc (0 : ℝ) b ∧
          v = f_i (z + p.2 0) - (α_i * p.2 0 + β_i * p.1 0)}

/-- A value belongs to the one-step candidate set exactly when a feasible pair `p` shifts `z`
into `[0, b]` and the value equals `f_i (z + p.2 0)` less the affine lifting cost of `p`. -/
@[simp] theorem mem_flow_cover_recursive_lifting_step_values_iff
    {b a_i : ℝ} {f_i : ℝ → ℝ} {α_i β_i z v : ℝ} :
    v ∈ flow_cover_recursive_lifting_step_values b a_i f_i α_i β_i z ↔
      ∃ p : (Fin 1 → ℝ) × (Fin 1 → ℝ),
        p ∈ one_step_flow_set a_i ∧
          z + p.2 0 ∈ Set.Icc (0 : ℝ) b ∧
            v = f_i (z + p.2 0) - (α_i * p.2 0 + β_i * p.1 0) :=
  Iff.rfl

/-- The one-step update of `f_i` at `z` is the infimum of the feasible shifted values after
subtracting the affine lifting costs. -/
@[expose] noncomputable def flow_cover_recursive_lifting_step
    (b a_i : ℝ) (f_i : ℝ → ℝ) (α_i β_i : ℝ) (z : ℝ) : ℝ :=
  sInf (flow_cover_recursive_lifting_step_values b a_i f_i α_i β_i z)

/-- The updated profile at `z` equals the infimum of the one-step candidate set at `z`. -/
theorem flow_cover_recursive_lifting_step_eq
    (b a_i : ℝ) (f_i : ℝ → ℝ) (α_i β_i z : ℝ) :
    flow_cover_recursive_lifting_step b a_i f_i α_i β_i z =
      sInf (flow_cover_recursive_lifting_step_values b a_i f_i α_i β_i z) :=
  rfl

/-- The recursive lifting family starts at the flow-cover lifting profile evaluated with the
excess of the full cover index set. At stage `k + 1` for `k < m`, the capacity and
coefficients at index `k` update the preceding profile. The profile stays fixed once
all `m` triples have been used. -/
@[expose] noncomputable def flow_cover_recursive_lifting_function
    {t m : ℕ} (b : ℝ) (coverCapacity : Fin t → ℝ)
    (liftCapacity α β : Fin m → ℝ) (i : ℕ) : ℝ → ℝ :=
  Nat.rec
    (flow_cover_lifting_function
      b
      (flow_cover_excess coverCapacity b Finset.univ)
      coverCapacity)
    (fun k f_k ↦
      if hk : k < m then
        flow_cover_recursive_lifting_step
          b
          (liftCapacity ⟨k, hk⟩)
          f_k
          (α ⟨k, hk⟩)
          (β ⟨k, hk⟩)
      else
        f_k)
    i

/-- Stage zero is the canonical flow-cover lifting profile with the excess of the full
cover index set. -/
@[simp] theorem flow_cover_recursive_lifting_function_zero
    {t m : ℕ} (b : ℝ) (coverCapacity : Fin t → ℝ)
    (liftCapacity α β : Fin m → ℝ) :
    flow_cover_recursive_lifting_function b coverCapacity liftCapacity α β 0 =
      flow_cover_lifting_function
        b
        (flow_cover_excess coverCapacity b Finset.univ)
        coverCapacity :=
  rfl

/-- For `k < m`, stage `k + 1` is the update of stage `k` with the lifting capacity
and both lifting coefficients at index `k`. -/
theorem flow_cover_recursive_lifting_function_succ
    {t m : ℕ} (b : ℝ) (coverCapacity : Fin t → ℝ)
    (liftCapacity α β : Fin m → ℝ)
    {k : ℕ} (hk : k < m) :
    flow_cover_recursive_lifting_function b coverCapacity liftCapacity α β (k + 1) =
      flow_cover_recursive_lifting_step
        b
        (liftCapacity ⟨k, hk⟩)
        (flow_cover_recursive_lifting_function b coverCapacity liftCapacity α β k)
        (α ⟨k, hk⟩)
        (β ⟨k, hk⟩) := by
  simp [flow_cover_recursive_lifting_function, hk]

/-- If `g` agrees on `[0, b]` with a profile `f` that is superadditive there and the
one-step coefficients are valid for `g` on the full one-step flow set, updating `g`
at `z ∈ [0, b]` returns `f z`. -/
lemma flowCoverRecursiveLiftingStep_eq_of_eqOn
    {b a_i : ℝ} {f g : ℝ → ℝ} {α_i β_i z : ℝ}
    (hsuper : SequenceIndependentLifting.is_superadditive_on_Icc f b)
    (heq : Set.EqOn g f (Set.Icc (0 : ℝ) b))
    (hvalid : one_step_lifting_valid a_i g α_i β_i)
    (hz : z ∈ Set.Icc (0 : ℝ) b) :
    flow_cover_recursive_lifting_step b a_i g α_i β_i z = f z := by
  -- Every candidate dominates `f z`: validity removes its affine cost, and
  -- superadditivity separates the resulting reference value at `z + p.2 0`.
  have hlower :
      ∀ v ∈ flow_cover_recursive_lifting_step_values b a_i g α_i β_i z, f z ≤ v := by
    intro v hv
    rcases mem_flow_cover_recursive_lifting_step_values_iff.mp hv with
      ⟨p, hp, hz_add, rfl⟩
    rcases mem_one_step_flow_set_iff.mp hp with ⟨_, hy_nonneg, _⟩
    have hy : p.2 0 ∈ Set.Icc (0 : ℝ) b := by
      constructor
      · exact hy_nonneg
      · linarith [hz.1, hz_add.2]
    have hseparate : f z ≤ f (z + p.2 0) - f (p.2 0) := by
      linarith [hsuper hz hy hz_add]
    calc
      f z ≤ f (z + p.2 0) - f (p.2 0) := hseparate
      _ = g (z + p.2 0) - g (p.2 0) := by rw [heq hz_add, heq hy]
      _ ≤ g (z + p.2 0) - (α_i * p.2 0 + β_i * p.1 0) := by
        linarith [hvalid hp]
  have hbdd : BddBelow (flow_cover_recursive_lifting_step_values b a_i g α_i β_i z) :=
    ⟨f z, hlower⟩
  -- The zero pair realizes exactly `f z`, so the infimum also lies below `f z`.
  have hf_mem : f z ∈ flow_cover_recursive_lifting_step_values b a_i g α_i β_i z := by
    refine mem_flow_cover_recursive_lifting_step_values_iff.mpr ?_
    refine ⟨((fun _ : Fin 1 ↦ (0 : ℝ)), fun _ : Fin 1 ↦ (0 : ℝ)),
      zero_mem_one_step_flow_set a_i, ?_, ?_⟩
    · simpa using hz
    · simpa using (heq hz).symm
  have hnonempty :
      (flow_cover_recursive_lifting_step_values b a_i g α_i β_i z).Nonempty :=
    ⟨f z, hf_mem⟩
  rw [flow_cover_recursive_lifting_step_eq]
  exact le_antisymm (csInf_le hbdd hf_mem) (le_csInf hnonempty hlower)

/-- If the initial flow-cover lifting profile is superadditive on `[0, b]` and each
coefficient pair is valid on its full one-step flow set for the profile at that stage,
every stage `k ≤ m` agrees with the initial profile on `[0, b]`. -/
lemma flowCoverRecursiveLiftingFunction_eq_of_le
    {t m : ℕ} (b : ℝ) (coverCapacity : Fin t → ℝ)
    (liftCapacity α β : Fin m → ℝ)
    (hsuper :
      SequenceIndependentLifting.is_superadditive_on_Icc
        (flow_cover_lifting_function
          b
          (flow_cover_excess coverCapacity b Finset.univ)
          coverCapacity)
        b)
    (hvalid :
      ∀ i : Fin m,
        one_step_lifting_valid
          (liftCapacity i)
          (flow_cover_recursive_lifting_function b coverCapacity liftCapacity α β i)
          (α i)
          (β i))
    {k : ℕ} (hk : k ≤ m) :
    Set.EqOn
      (flow_cover_recursive_lifting_function b coverCapacity liftCapacity α β k)
      (flow_cover_lifting_function
        b
        (flow_cover_excess coverCapacity b Finset.univ)
        coverCapacity)
      (Set.Icc (0 : ℝ) b) := by
  -- Induct over the stage while retaining the bound needed to form its `Fin m` index.
  induction k with
  | zero =>
      intro z hz
      simp only [flow_cover_recursive_lifting_function_zero]
  | succ k ih =>
      have hklt : k < m := Nat.lt_of_succ_le hk
      have hk_le : k ≤ m := Nat.le_of_lt hklt
      intro z hz
      rw [flow_cover_recursive_lifting_function_succ b coverCapacity liftCapacity α β hklt]
      exact
        flowCoverRecursiveLiftingStep_eq_of_eqOn
          hsuper (ih hk_le) (hvalid ⟨k, hklt⟩) hz

/-- For nonnegative cover capacities whose full index set is a flow cover, every recursive
stage through `m` agrees with the initial flow-cover lifting profile on `[0, b]` if each
coefficient pair is valid on its full one-step flow set for the profile at that stage. -/
theorem flow_cover_recursive_lifting_eq_lifting_function
    {t m : ℕ} (b : ℝ) (coverCapacity : Fin t → ℝ)
    (liftCapacity α β : Fin m → ℝ)
    (hcover_nonneg : ∀ j, 0 ≤ coverCapacity j)
    (hcover : IsFlowCover coverCapacity b Finset.univ)
    (hvalid :
      ∀ i : Fin m,
        one_step_lifting_valid
          (liftCapacity i)
          (flow_cover_recursive_lifting_function b coverCapacity liftCapacity α β i)
          (α i)
          (β i))
    (i : Fin (m + 1)) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) b) :
    flow_cover_recursive_lifting_function b coverCapacity liftCapacity α β i z =
      flow_cover_lifting_function
        b
        (flow_cover_excess coverCapacity b Finset.univ)
        coverCapacity z := by
  -- The full-cover hypotheses make the initial profile superadditive.
  have hsuper :=
    flow_cover_lifting_function_is_superadditive_on_Icc
      b coverCapacity hcover_nonneg hcover
  have hi : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
  -- Specialize the bounded-stage invariant at the requested `Fin (m + 1)` stage and point.
  exact
    flowCoverRecursiveLiftingFunction_eq_of_le
      b coverCapacity liftCapacity α β hsuper hvalid hi hz

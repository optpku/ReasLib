/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang, Yijie Wang, Yuhao Jiang, Zaiwen Wen, Yifan Bai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr

/-!
# Global and feasible minimizers of a function

The sets of points at which a function into a preorder attains its minimum on the whole ambient
type or on a feasible set, together with their characterizations by `IsMinOn` and by pointwise
comparison. Strict minimizers are feasible points whose objective values are strictly smaller
than those of all distinct feasible points.
-/

section StrictMinOn

variable {α : Type*} {β : Type*} [Preorder β]

/-- A strict minimizer of `f` on `s` is a point of `s` whose value is strictly smaller than that
of every distinct point of `s`. -/
public class IsStrictMinOn (f : α → β) (s : Set α) (a : α) : Prop where
  mem : a ∈ s
  objective_lt (x : α) (_ : x ∈ s) (_ : x ≠ a) : f a < f x

/-- A point strictly minimizes `f` on `s` exactly when it belongs to `s` and its objective value
is strictly smaller than that of every distinct point of `s`. -/
public theorem isStrictMinOn_iff
    (f : α → β) (s : Set α) (a : α) :
    IsStrictMinOn f s a ↔ a ∈ s ∧ ∀ x : α, x ∈ s → x ≠ a → f a < f x := by
  constructor
  · intro h
    exact ⟨h.mem, h.objective_lt⟩
  · rintro ⟨ha, hlt⟩
    exact ⟨ha, hlt⟩

/-- A strict minimizer on `s` is, in particular, a minimizer on `s`. -/
public theorem IsStrictMinOn.isMinOn
    {f : α → β} {s : Set α} {a : α} (h : IsStrictMinOn f s a) :
    IsMinOn f s a := by
  rw [isMinOn_iff]
  intro x hx
  by_cases hxa : x = a
  · simp [hxa]
  · exact le_of_lt (h.objective_lt x hx hxa)

/-- On `Set.univ`, a point strictly minimizes `f` exactly when its objective value is strictly
smaller than that of every distinct point. -/
public theorem isStrictMinOn_univ_iff
    (f : α → β) (a : α) :
    IsStrictMinOn f Set.univ a ↔ ∀ x : α, x ≠ a → f a < f x := by
  rw [isStrictMinOn_iff]
  simp

/-- The sole point of a singleton strictly minimizes any objective on that singleton. -/
public instance IsStrictMinOn.instSingleton (f : α → β) (a : α) :
    IsStrictMinOn f ({a} : Set α) a where
  mem := Set.mem_singleton a
  objective_lt _ hx hne := (hne (Set.mem_singleton_iff.mp hx)).elim

end StrictMinOn

/-- A global minimizer of a function into a linear order has strictly smaller objective value
than any nonminimizer. -/
public theorem IsMinOn.lt_of_not_isMinOn_univ
    {X Y : Type*} [LinearOrder Y] {f : X → Y} {x xStar : X}
    (hxStar : IsMinOn f Set.univ xStar) (hx : ¬ IsMinOn f Set.univ x) :
    f xStar < f x := by
  apply lt_of_not_ge
  intro hle
  exact hx (isMinOn_univ_iff.mpr fun y ↦ hle.trans (isMinOn_univ_iff.mp hxStar y))

universe u v

variable {E : Type u} {α : Type v} [Preorder α]

/-- The set of global minimizers of `f : E → α`, that is, the points `x` such that `f x ≤ f y` for every `y`. -/
public def unconstrained_problem_solutions (f : E → α) : Set E :=
  {x | IsMinOn f Set.univ x}

/-- A point lies in the set of global minimizers of `f` exactly when it minimizes `f` on the whole type in the sense of `IsMinOn`. -/
public theorem mem_unconstrained_problem_solutions_iff {f : E → α} {x : E} :
    x ∈ unconstrained_problem_solutions f ↔ IsMinOn f Set.univ x := by
  rfl

/-- A point lies in the set of global minimizers of `f` exactly when `f` is at most `f` at every other point. -/
public theorem mem_unconstrained_problem_solutions_iff_forall_le {f : E → α} {x : E} :
    x ∈ unconstrained_problem_solutions f ↔ ∀ y, f x ≤ f y := by
  rw [mem_unconstrained_problem_solutions_iff]
  simpa using (isMinOn_univ_iff (f := f) (a := x))

/-- Transporting an objective along an equivalence preserves and reflects its global minimizers. -/
public theorem mem_unconstrained_problem_solutions_comp_equiv_iff {D : Type*}
    (f : E → α) (e : D ≃ E) (x : D) :
    x ∈ unconstrained_problem_solutions (f ∘ e) ↔ e x ∈ unconstrained_problem_solutions f := by
  rw [mem_unconstrained_problem_solutions_iff_forall_le,
    mem_unconstrained_problem_solutions_iff_forall_le]
  exact e.forall_congr_right (q := fun y ↦ f (e x) ≤ f y)

section AttainedInfimum

variable {β : Type*} [ConditionallyCompleteLinearOrder β]

/-- When `f` attains a global minimum, its infimum is a lower bound for every value of `f`. -/
public theorem iInf_le_of_nonempty_solutions
    (f : E → β) (h_solution : (unconstrained_problem_solutions f).Nonempty) (z : E) :
    iInf f ≤ f z := by
  obtain ⟨x, hx⟩ := h_solution
  have hmin := mem_unconstrained_problem_solutions_iff.mp hx
  have h_lower : BddBelow (Set.range f) := ⟨f x, by
    rintro _ ⟨y, rfl⟩
    exact isMinOn_univ_iff.mp hmin y⟩
  exact ciInf_le h_lower z

/-- When `f` attains a global minimum, its minimizers are exactly the points whose value
equals the infimum of `f`. -/
public theorem mem_unconstrained_problem_solutions_iff_eq_iInf
    (f : E → β) (h_solution : (unconstrained_problem_solutions f).Nonempty) (x : E) :
    x ∈ unconstrained_problem_solutions f ↔ f x = iInf f := by
  rw [mem_unconstrained_problem_solutions_iff]
  constructor
  · intro hx
    have hrange : Set.range (fun y : (Set.univ : Set E) ↦ f y) = Set.range f := by
      ext a
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨y.val, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨⟨y, Set.mem_univ y⟩, rfl⟩
    have hinf := hx.iInf_eq (Set.mem_univ x)
    rw [iInf, hrange] at hinf
    exact hinf.symm
  · intro hx
    rw [isMinOn_univ_iff]
    intro y
    rw [hx]
    exact iInf_le_of_nonempty_solutions f h_solution y

end AttainedInfimum

/-- The set of feasible points that minimize `f` over `C`. -/
@[expose] public def constrained_problem_solutions (f : E → α) (C : Set E) : Set E :=
  {x | x ∈ C ∧ IsMinOn f C x}

/-- A point belongs to `constrained_problem_solutions f C` exactly when it is feasible for `C` and
minimizes `f` on `C`. -/
@[simp] public theorem mem_constrained_problem_solutions_iff {f : E → α} {C : Set E} {x : E} :
    x ∈ constrained_problem_solutions f C ↔ x ∈ C ∧ IsMinOn f C x := by
  -- Unfolding the solution-set definition exposes the feasibility and minimizer conditions.
  rfl

/-- A point solves the constrained problem exactly when it lies in `C` and its objective value is
less than or equal to that of every feasible point. -/
public theorem mem_constrained_problem_solutions_iff_mem_and_forall_le {f : E → α} {C : Set E} {x : E} :
    x ∈ constrained_problem_solutions f C ↔ x ∈ C ∧ ∀ y ∈ C, f x ≤ f y := by
  -- First rewrite solution-set membership, then expand `IsMinOn` to the pointwise order condition.
  rw [mem_constrained_problem_solutions_iff, isMinOn_iff]

universe w

/-- A minimizer on a sublevel set is a global minimizer if it belongs to that sublevel set. -/
public theorem isMinOn_univ_of_isMinOn_sublevel
    {β : Type w} [LinearOrder β] {G : E → β} {a : β} {y : E}
    (hy : y ∈ {u | G u ≤ a}) (hmin : IsMinOn G {u | G u ≤ a} y) :
    IsMinOn G Set.univ y := by
  -- Compare with competitors inside the sublevel set by minimality, and with points outside by
  -- the strict sublevel inequality.
  rw [isMinOn_univ_iff]
  intro z
  by_cases hz : z ∈ {u | G u ≤ a}
  · exact hmin hz
  · have hlt : a < G z := lt_of_not_ge hz
    exact le_trans hy hlt.le

/-- The objective value at a feasible minimizer is a least element of the image of
the feasible set in any preorder. -/
public theorem IsMinOn.isLeast_image {f : E → α} {s : Set E} {a : E}
    (ha : a ∈ s) (hmin : IsMinOn f s a) : IsLeast (f '' s) (f a) := by
  refine ⟨⟨a, ha, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (isMinOn_iff.mp hmin) x hx

/-- A minimizer of `f` that belongs to `C` realizes the infimum of `f '' C` in a
complete infimum semilattice. -/
public theorem IsMinOn.eq_sInf_image {β : Type w} [CompleteSemilatticeInf β]
    {f : E → β} {C : Set E} {x : E} (hx : x ∈ C) (hmin : IsMinOn f C x) :
    f x = sInf (f '' C) := by
  have hglb : IsGLB (f '' C) (f x) := by
    simpa only [Set.image] using IsMinOn.isGLB hx hmin
  exact hglb.unique (isGLB_sInf (f '' C))

/-- A function into a complete infimum semilattice has a minimizer in `C` exactly when
some point of `C` realizes the infimum of `f '' C`. -/
public theorem exists_isMinOn_iff_exists_eq_sInf_image {β : Type w} [CompleteSemilatticeInf β]
    (f : E → β) (C : Set E) :
    (∃ x ∈ C, IsMinOn f C x) ↔ ∃ x ∈ C, f x = sInf (f '' C) := by
  constructor
  · rintro ⟨x, hxC, hmin⟩
    exact ⟨x, hxC, IsMinOn.eq_sInf_image hxC hmin⟩
  · rintro ⟨x, hxC, hx⟩
    refine ⟨x, hxC, ?_⟩
    rw [isMinOn_iff]
    intro y hyC
    rw [hx]
    exact sInf_le (Set.mem_image_of_mem f hyC)

/-- A maximizer of `f` that belongs to `C` realizes the supremum of `f '' C` in a
complete supremum semilattice. -/
public theorem IsMaxOn.eq_sSup_image {β : Type w} [CompleteSemilatticeSup β]
    {f : E → β} {C : Set E} {x : E} (hx : x ∈ C) (hmax : IsMaxOn f C x) :
    f x = sSup (f '' C) := by
  have hlub : IsLUB (f '' C) (f x) := by
    simpa only [Set.image] using IsMaxOn.isLUB hx hmax
  exact hlub.unique (isLUB_sSup (f '' C))

/-- A function into a complete supremum semilattice has a maximizer in `C` exactly when
some point of `C` realizes the supremum of `f '' C`. -/
public theorem exists_isMaxOn_iff_exists_eq_sSup_image {β : Type w} [CompleteSemilatticeSup β]
    (f : E → β) (C : Set E) :
    (∃ x ∈ C, IsMaxOn f C x) ↔ ∃ x ∈ C, f x = sSup (f '' C) := by
  constructor
  · rintro ⟨x, hxC, hmax⟩
    exact ⟨x, hxC, IsMaxOn.eq_sSup_image hxC hmax⟩
  · rintro ⟨x, hxC, hx⟩
    refine ⟨x, hxC, ?_⟩
    rw [isMaxOn_iff]
    intro y hyC
    rw [hx]
    exact le_sSup (Set.mem_image_of_mem f hyC)

/-- Two objectives have the same minimizers if a common restriction
maps the larger feasible set to the smaller one, strictly improves both objectives at any
point it changes, and makes the objectives differ by a constant. -/
public theorem isMinOn_iff_of_commonRestriction {E : Type*} {A B : Set E}
    (f g : E → ℝ) (restrict : E → E) (shift : ℝ) (hAB : A ⊆ B)
    (hFeas : ∀ y ∈ B, restrict y ∈ A)
    (hf : ∀ y ∈ A, y = restrict y ∨ f (restrict y) < f y)
    (hg : ∀ y ∈ B, y = restrict y ∨ g (restrict y) < g y)
    (hShift : ∀ y, f (restrict y) = g (restrict y) + shift) (x : E) :
    (x ∈ A ∧ IsMinOn f A x) ↔ (x ∈ B ∧ IsMinOn g B x) := by
  -- Fixed points inherit the constant shift, and restriction never increases either loss.
  have shiftFixed (hFix : x = restrict x) : f x = g x + shift :=
    (congrArg f hFix).trans ((hShift x).trans (congrArg (fun z ↦ g z + shift) hFix.symm))
  simp only [isMinOn_iff]
  constructor
  · rintro ⟨hx, hMin⟩
    -- Minimality rules out strict improvement; compare with restricted competitors in `A`.
    have hFix := (hf x hx).resolve_right (not_lt_of_ge (hMin _ (hFeas x (hAB hx))))
    refine ⟨hAB hx, fun y hy ↦ (add_le_add_iff_right shift).mp ?_⟩
    have hDescent : g (restrict y) ≤ g y := (hg y hy).elim
      (fun h ↦ (congrArg g h.symm).le) le_of_lt
    calc
      g x + shift = f x := (shiftFixed hFix).symm
      _ ≤ f (restrict y) := hMin _ (hFeas y hy)
      _ = g (restrict y) + shift := hShift y
      _ ≤ g y + shift := add_le_add_left hDescent _
  · rintro ⟨hx, hMin⟩
    -- In the other direction the fixed-point property also gives feasibility in `A`.
    have hFix := (hg x hx).resolve_right (not_lt_of_ge (hMin _ (hAB (hFeas x hx))))
    refine ⟨hFix.symm ▸ hFeas x hx, fun y hy ↦ ?_⟩
    have hDescent : f (restrict y) ≤ f y := (hf y hy).elim
      (fun h ↦ (congrArg f h.symm).le) le_of_lt
    calc
      f x = g x + shift := shiftFixed hFix
      _ ≤ g (restrict y) + shift := add_le_add_left (hMin _ (hAB (hFeas y (hAB hy)))) _
      _ = f (restrict y) := (hShift y).symm
      _ ≤ f y := hDescent

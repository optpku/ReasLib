/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Zaiwen Wen
-/

module

public import ReasLib.Topology.Semicontinuity.EnvelopeEpigraph
public import ReasLib.Topology.Semicontinuity.EReal
public import ReasLib.Analysis.Convex.ProperFunctionOn

/-!
# Closure of extended-real convex functions

For functions on finite real coordinate spaces, lower semicontinuity is
equivalent to closedness of the real-height epigraph and of every real
sublevel set. A closed improper convex function is constant positive
infinity or constant negative infinity.

The convex closure is the lower semicontinuous hull for functions that
avoid negative infinity. In this case it is given by the neighborhood
liminf, and its real-height epigraph is the closure of the original
epigraph. If the function takes negative infinity anywhere, its convex
closure is constant negative infinity. Convex closure is monotone and
preserves the infimum.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 7.
-/

@[expose] public section

open scoped Topology

/-- Closedness of the real-height epigraph gives closedness of each real sublevel set. -/
lemma closed_sublevel_of_closed_epigraph {n : Nat} {f : (Fin n → ℝ) → EReal}
    (h : IsClosed (epigraph (S := (Set.univ : Set (Fin n → ℝ))) f)) :
    ∀ α : ℝ, IsClosed {x | f x ≤ (α : EReal)} := by
  rw [epigraph_univ_eq_realEpigraph] at h
  exact isClosed_realSublevelSet_of_isClosed_realEpigraph h

/-- Closedness of every real sublevel set gives closedness of the real-height epigraph. -/
lemma closed_epigraph_of_closed_sublevel {n : Nat} {f : (Fin n → ℝ) → EReal}
    (h : ∀ α : ℝ, IsClosed {x | f x ≤ (α : EReal)}) :
    IsClosed (epigraph (S := (Set.univ : Set (Fin n → ℝ))) f) := by
  rw [epigraph_univ_eq_realEpigraph]
  exact ((lowerSemicontinuous_iff_isClosed_real_sublevelSets f).mpr h).isClosed_real_epigraph

/-- Lower semicontinuity, closedness of all real sublevel sets, and closedness of the
real-height epigraph are equivalent for extended-real-valued coordinate functions. -/
theorem lowerSemicontinuous_iff_closed_sublevel_iff_closed_epigraph {n : Nat}
    (f : (Fin n → ℝ) → EReal) :
    (LowerSemicontinuous f ↔ ∀ α : ℝ, IsClosed {x | f x ≤ (α : EReal)}) ∧
      ((∀ α : ℝ, IsClosed {x | f x ≤ (α : EReal)}) ↔
        IsClosed (epigraph (S := (Set.univ : Set (Fin n → ℝ))) f)) :=
  ⟨lowerSemicontinuous_iff_isClosed_real_sublevelSets f,
    ⟨closed_epigraph_of_closed_sublevel, closed_sublevel_of_closed_epigraph⟩⟩

/-- The convex closure is the lower semicontinuous hull when the function avoids bottom,
and is constant bottom when the function attains bottom. -/
noncomputable def convexFunctionClosure {n : Nat} (f : (Fin n → Real) → EReal) :
    (Fin n → Real) → EReal := by
  classical
  by_cases h : ∀ x, f x ≠ (⊥ : EReal)
  · exact lowerSemicontinuousHull f
  · exact fun _ => (⊥ : EReal)

/-- An extended-real-valued coordinate function is closed convex when it is convex and
lower semicontinuous. -/
def ERealFunction.ClosedConvexFunction {n : Nat} (f : (Fin n → Real) → EReal) : Prop :=
  ConvexFunction f ∧ LowerSemicontinuous f

/-- If `f` is lower semicontinuous and never `⊥`, then its closure is itself. -/
lemma convexFunctionClosure_eq_of_no_bot {n : Nat} {f : (Fin n → Real) → EReal}
    (hls : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ (⊥ : EReal)) :
    convexFunctionClosure f = f := by
  classical
  have hEq : lowerSemicontinuousHull f = f :=
    lowerSemicontinuousHull_eq_of_lsc (n := n) (f := f) hls
  simp [convexFunctionClosure, hbot, hEq]

/-- A closed convex function that never takes the value `⊥` equals its convex closure. -/
theorem convexFunctionClosure_eq_of_closedConvexFunction {n : Nat}
    {f : (Fin n → Real) → EReal} (hf : ERealFunction.ClosedConvexFunction f)
    (hbot : ∀ x, f x ≠ (⊥ : EReal)) :
    convexFunctionClosure f = f := by
  exact convexFunctionClosure_eq_of_no_bot (f := f) hf.2 hbot

/-- A proper convex function on the whole coordinate space is closed exactly when it is
lower semicontinuous. -/
theorem properConvexFunction_closed_iff_lowerSemicontinuous {n : Nat}
    {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    ERealFunction.ClosedConvexFunction f ↔ LowerSemicontinuous f := by
  have hconv : ConvexFunction f := hf.1
  constructor
  · intro hclosed
    exact hclosed.2
  · intro hls
    exact ⟨hconv, hls⟩

/-- The constant top function is closed convex and improper. -/
lemma closed_improper_const_top {n : Nat} :
    ERealFunction.ClosedConvexFunction (fun _ : (Fin n → Real) => (⊤ : EReal)) ∧
      ImproperConvexFunctionOn (Set.univ : Set (Fin n → Real))
        (fun _ : (Fin n → Real) => (⊤ : EReal)) := by
  have hset_epi :
      epigraph (Set.univ : Set (Fin n → Real)) (fun _ => (⊤ : EReal)) = (∅) := by
    ext p
    constructor
    · intro hp
      exact ((not_top_le_coe p.2) hp.2).elim
    · intro hp
      exact hp.elim
  have hconv : ConvexFunction (fun _ : (Fin n → Real) => (⊤ : EReal)) :=
    convexFunctionOn_const_top Set.univ
  have hlsc : LowerSemicontinuous (fun _ : (Fin n → Real) => (⊤ : EReal)) :=
    lowerSemicontinuous_const
  have hclosed : ERealFunction.ClosedConvexFunction (fun _ : (Fin n → Real) => (⊤ : EReal)) :=
    ⟨hconv, hlsc⟩
  have himproper :
      ImproperConvexFunctionOn (Set.univ : Set (Fin n → Real))
        (fun _ : (Fin n → Real) => (⊤ : EReal)) := by
    refine ⟨?_, ?_⟩
    · exact hconv
    · intro hproper
      rcases hproper with ⟨_, hne_epi, _⟩
      rcases hne_epi with ⟨p, hp⟩
      simp [hset_epi] at hp
  exact ⟨hclosed, himproper⟩

/-- The constant bottom function is closed convex and improper. -/
lemma closed_improper_const_bot {n : Nat} :
    ERealFunction.ClosedConvexFunction (fun _ : (Fin n → Real) => (⊥ : EReal)) ∧
      ImproperConvexFunctionOn (Set.univ : Set (Fin n → Real))
        (fun _ : (Fin n → Real) => (⊥ : EReal)) := by
  have hset_epi :
      epigraph (Set.univ : Set (Fin n → Real)) (fun _ => (⊥ : EReal)) =
        (Set.univ : Set ((Fin n → Real) × Real)) := by
    ext p
    constructor
    · intro hp
      exact Set.mem_univ p
    · intro hp
      exact ⟨by exact Set.mem_univ p.1, bot_le⟩
  have hconv : ConvexFunction (fun _ : (Fin n → Real) => (⊥ : EReal)) := by
    unfold ConvexFunction ConvexFunctionOn
    simpa [hset_epi] using
      (convex_univ : Convex ℝ (Set.univ : Set ((Fin n → Real) × Real)))
  have hlsc : LowerSemicontinuous (fun _ : (Fin n → Real) => (⊥ : EReal)) :=
    lowerSemicontinuous_const
  have hclosed : ERealFunction.ClosedConvexFunction (fun _ : (Fin n → Real) => (⊥ : EReal)) :=
    ⟨hconv, hlsc⟩
  have himproper :
      ImproperConvexFunctionOn (Set.univ : Set (Fin n → Real))
        (fun _ : (Fin n → Real) => (⊥ : EReal)) := by
    refine ⟨?_, ?_⟩
    · exact hconv
    · intro hproper
      rcases hproper with ⟨_, _, hnotbot⟩
      have hbot := hnotbot (0 : Fin n → Real) (by simp)
      exact hbot rfl
  exact ⟨hclosed, himproper⟩

/-- An improper convex function has empty real-height epigraph or attains bottom on its
constraint set. -/
lemma improperConvexFunctionOn_cases_epigraph_empty_or_bot {n : Nat}
    {S : Set (Fin n → Real)} {f : (Fin n → Real) → EReal}
    (h : ImproperConvexFunctionOn S f) :
    (¬ Set.Nonempty (epigraph S f)) ∨ ∃ x ∈ S, f x = (⊥ : EReal) := by
  classical
  rcases h with ⟨hconv, hnotproper⟩
  by_cases hne : Set.Nonempty (epigraph S f)
  · by_cases hbot : ∀ x ∈ S, f x ≠ (⊥ : EReal)
    · have hproper : ProperConvexFunctionOn S f := ⟨hconv, hne, hbot⟩
      exact (hnotproper hproper).elim
    · right
      push Not at hbot
      rcases hbot with ⟨x, hxS, hxbot⟩
      exact ⟨x, hxS, hxbot⟩
  · left
    exact hne

/-- If the real-height epigraph over a set is empty, the function is identically top on that set. -/
lemma epigraph_empty_imp_forall_top {n : Nat} {S : Set (Fin n → Real)}
    {f : (Fin n → Real) → EReal} (h : ¬ Set.Nonempty (epigraph S f)) :
    ∀ x ∈ S, f x = (⊤ : EReal) := by
  classical
  intro x hxS
  by_contra hne
  have hlt : f x < (⊤ : EReal) := (lt_top_iff_ne_top).2 hne
  have hxdom : x ∈ effectiveDomain S f := by
    have hx' : x ∈ {x | x ∈ S ∧ f x < (⊤ : EReal)} := ⟨hxS, hlt⟩
    simpa [effectiveDomain_eq] using hx'
  have hdom : Set.Nonempty (effectiveDomain S f) := ⟨x, hxdom⟩
  have hne_epi : Set.Nonempty (epigraph S f) :=
    (nonempty_epigraph_iff_nonempty_effectiveDomain (S := S) (f := f)).2 hdom
  exact h hne_epi

/-- If a function attains bottom, its convex closure is the constant bottom function. -/
lemma convexFunctionClosure_eq_bot_of_exists_bot {n : Nat}
    {f : (Fin n → Real) → EReal} (h : ∃ x, f x = (⊥ : EReal)) :
    convexFunctionClosure f = (fun _ => (⊥ : EReal)) := by
  classical
  have h' : ¬ ∀ x, f x ≠ (⊥ : EReal) := by
    intro hne
    rcases h with ⟨x, hx⟩
    exact hne x hx
  simp [convexFunctionClosure, h']

/-- The convex closure of the constant top function is itself. -/
lemma convexFunctionClosure_const_top {n : Nat} :
    convexFunctionClosure (fun _ : (Fin n → Real) => (⊤ : EReal)) =
      (fun _ : (Fin n → Real) => (⊤ : EReal)) := by
  classical
  have hne :
      ∀ x : (Fin n → Real),
        (fun _ : (Fin n → Real) => (⊤ : EReal)) x ≠ (⊥ : EReal) := by
    intro x
    simp
  have hspec :=
    Classical.choose_spec
      (exists_lowerSemicontinuousHull (n := n)
        (fun _ : (Fin n → Real) => (⊤ : EReal)))
  have hls : LowerSemicontinuous (fun _ : (Fin n → Real) => (⊤ : EReal)) :=
    lowerSemicontinuous_const
  have hle :
      lowerSemicontinuousHull (fun _ : (Fin n → Real) => (⊤ : EReal)) ≤
        (fun _ : (Fin n → Real) => (⊤ : EReal)) :=
    hspec.2.1
  have hge :
      (fun _ : (Fin n → Real) => (⊤ : EReal)) ≤
        lowerSemicontinuousHull (fun _ : (Fin n → Real) => (⊤ : EReal)) := by
    have hle_self :
        (fun _ : (Fin n → Real) => (⊤ : EReal)) ≤
          (fun _ : (Fin n → Real) => (⊤ : EReal)) := by
      intro x
      rfl
    exact hspec.2.2 _ hls hle_self
  have hEq :
      lowerSemicontinuousHull (fun _ : (Fin n → Real) => (⊤ : EReal)) =
        (fun _ : (Fin n → Real) => (⊤ : EReal)) :=
    le_antisymm hle hge
  simp [convexFunctionClosure, hEq]

/-- An improper convex function on the whole coordinate space is a fixed point of convex
closure exactly when it is constant top or constant bottom. -/
theorem closed_improperConvexFunction_eq_top_or_bot {n : Nat}
    {f : (Fin n → Real) → EReal} :
    (convexFunctionClosure f = f ∧
        ImproperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) ↔
      f = (fun _ => (⊤ : EReal)) ∨ f = (fun _ => (⊥ : EReal)) := by
  constructor
  · intro h
    rcases h with ⟨hcl, himp⟩
    rcases
        improperConvexFunctionOn_cases_epigraph_empty_or_bot
          (S := (Set.univ : Set (Fin n → Real))) (f := f) himp with
      hcase | hcase
    · left
      funext x
      have hx : x ∈ (Set.univ : Set (Fin n → Real)) := by simp
      exact
        epigraph_empty_imp_forall_top (S := (Set.univ : Set (Fin n → Real))) (f := f)
          hcase x hx
    · right
      rcases hcase with ⟨x, hxS, hxbot⟩
      have hclbot :
          convexFunctionClosure f = (fun _ => (⊥ : EReal)) :=
        convexFunctionClosure_eq_bot_of_exists_bot (f := f) ⟨x, hxbot⟩
      calc
        f = convexFunctionClosure f := by symm; exact hcl
        _ = (fun _ => (⊥ : EReal)) := hclbot
  · intro h
    rcases h with h | h
    · subst f
      refine ⟨?_, (closed_improper_const_top (n := n)).2⟩
      simpa using (convexFunctionClosure_const_top (n := n))
    · subst f
      refine ⟨?_, (closed_improper_const_bot (n := n)).2⟩
      have hcl :
          convexFunctionClosure (fun _ : (Fin n → Real) => (⊥ : EReal)) =
            (fun _ : (Fin n → Real) => (⊥ : EReal)) :=
        convexFunctionClosure_eq_bot_of_exists_bot
          (f := fun _ : (Fin n → Real) => (⊥ : EReal)) ⟨(0 : Fin n → Real), rfl⟩
      simpa using hcl

/-- The closure of a real-height epigraph lies in the epigraph of each lower semicontinuous
minorant. -/
lemma closure_epigraph_subset_epigraph_of_lsc_le {n : Nat}
    {f g : (Fin n → ℝ) → EReal}
    (hg : LowerSemicontinuous g) (hle : g ≤ f) :
    closure (epigraph (S := (Set.univ : Set (Fin n → ℝ))) f) ⊆
      epigraph (S := (Set.univ : Set (Fin n → ℝ))) g := by
  rw [epigraph_univ_eq_realEpigraph f, epigraph_univ_eq_realEpigraph g]
  exact closure_minimal (realEpigraph_subset_realEpigraph_iff.mpr hle)
    hg.isClosed_real_epigraph

/-- The infimum in EReal of the real heights in each vertical slice of the epigraph closure. -/
noncomputable def epigraphClosureInf {n : Nat} (f : (Fin n → Real) → EReal) :
    (Fin n → Real) → EReal :=
  fun x =>
    sInf ((fun μ : Real => (μ : EReal)) '' {μ : Real |
      (x, μ) ∈ closure (epigraph (S := (Set.univ : Set (Fin n → Real))) f)})

/-- The real-height epigraph of the slice infimum is the closure of the original epigraph. -/
lemma closure_epigraph_eq_epigraph_sInf {n : Nat} (f : (Fin n → ℝ) → EReal) :
    epigraph (S := (Set.univ : Set (Fin n → ℝ))) (epigraphClosureInf f) =
      closure (epigraph (S := (Set.univ : Set (Fin n → ℝ))) f) := by
  have hHull : epigraphClosureInf f = ERealFunction.lowerSemicontinuousEnvelope f := by
    funext x
    unfold epigraphClosureInf
    rw [epigraph_univ_eq_realEpigraph, ← ERealFunction.epi_lowerSemicontinuousHull_eq_closure_epi]
    apply le_antisymm
    · by_contra! h
      obtain ⟨r, hr, hlt⟩ := EReal.exists_between_coe_real h
      have hmem : (x, r) ∈ realEpigraph (ERealFunction.lowerSemicontinuousEnvelope f) :=
        mem_realEpigraph.mpr hr.le
      have hbound :
          sInf ((fun μ : ℝ => (μ : EReal)) ''
            {μ : ℝ | (x, μ) ∈ realEpigraph (ERealFunction.lowerSemicontinuousEnvelope f)}) ≤
            (r : EReal) :=
        sInf_le ⟨r, hmem, rfl⟩
      exact (not_lt_of_ge hbound) hlt
    · apply le_sInf
      rintro _ ⟨r, hr, rfl⟩
      exact mem_realEpigraph.mp hr
  rw [hHull, epigraph_univ_eq_realEpigraph, epigraph_univ_eq_realEpigraph,
    ERealFunction.epi_lowerSemicontinuousHull_eq_closure_epi]

/-- When an extended-real-valued coordinate function avoids bottom, the real-height
epigraph of its convex closure is the closure of its epigraph, and its convex closure
evaluates to the neighborhood liminf. -/
theorem epigraph_convexFunctionClosure_eq_closure_epigraph {n : Nat}
    (f : (Fin n → ℝ) → EReal) (hbot : ∀ x, f x ≠ (⊥ : EReal)) :
    epigraph (S := (Set.univ : Set (Fin n → ℝ))) (convexFunctionClosure f) =
        closure (epigraph (S := (Set.univ : Set (Fin n → ℝ))) f) ∧
      ∀ x : Fin n → ℝ, convexFunctionClosure f x = Filter.liminf f (𝓝 x) := by
  classical
  have h : convexFunctionClosure f = ERealFunction.lowerSemicontinuousEnvelope f := by
    unfold convexFunctionClosure
    split
    · exact lowerSemicontinuousHull_eq_envelope f
    · contradiction
  rw [h, epigraph_univ_eq_realEpigraph, epigraph_univ_eq_realEpigraph]
  exact ⟨ERealFunction.epi_lowerSemicontinuousHull_eq_closure_epi f,
    ERealFunction.lowerSemicontinuousHull_eq_liminfAt f⟩

/-- For a coordinate function that avoids bottom, each real sublevel set of the convex
closure is the intersection of the closures of the weak sublevel sets at strictly higher
real thresholds. -/
theorem sublevel_convexFunctionClosure_eq_iInter_closure_sublevel {n : Nat}
    (f : (Fin n → Real) → EReal) (α : Real) (hbot : ∀ x, f x ≠ (⊥ : EReal)) :
    {x | convexFunctionClosure f x ≤ (α : EReal)} =
      ⋂ (μ : {μ : Real // μ > α}), closure {x | f x ≤ ((μ : Real) : EReal)} := by
  have hliminf := (epigraph_convexFunctionClosure_eq_closure_epigraph f hbot).2
  simp only [hliminf]
  exact sublevel_liminf_eq_iInter_closure_sublevel f α

/-- The convex closure of a function is pointwise below the function itself. -/
lemma convexFunctionClosure_le_self {n : Nat} (f : (Fin n → Real) → EReal) :
    convexFunctionClosure f ≤ f := by
  classical
  by_cases hbot : ∀ x, f x ≠ (⊥ : EReal)
  · simpa [convexFunctionClosure, hbot, lowerSemicontinuousHull_eq_envelope] using
      (ERealFunction.lowerSemicontinuousHull_isGreatest f).1.2
  · push Not at hbot
    rw [convexFunctionClosure_eq_bot_of_exists_bot hbot]
    exact fun _ ↦ bot_le

/-- The convex closure operator is monotone with respect to the pointwise order. -/
lemma convexFunctionClosure_mono {n : Nat} {f1 f2 : (Fin n → Real) → EReal}
    (h12 : f1 ≤ f2) : convexFunctionClosure f1 ≤ convexFunctionClosure f2 := by
  classical
  by_cases hbot1 : ∀ x, f1 x ≠ (⊥ : EReal)
  · have hbot2 : ∀ x, f2 x ≠ (⊥ : EReal) := by
      intro x hx
      have hle : f1 x ≤ (⊥ : EReal) := by simpa only [hx] using h12 x
      exact hbot1 x (le_bot_iff.mp hle)
    have hspec1 := (ERealFunction.lowerSemicontinuousHull_isGreatest f1).1
    have hle12 : ERealFunction.lowerSemicontinuousEnvelope f1 ≤
        ERealFunction.lowerSemicontinuousEnvelope f2 :=
      (ERealFunction.lowerSemicontinuousHull_isGreatest f2).2
        ⟨hspec1.1, hspec1.2.trans h12⟩
    simpa [convexFunctionClosure, hbot1, hbot2, lowerSemicontinuousHull_eq_envelope] using hle12
  · push Not at hbot1
    rw [convexFunctionClosure_eq_bot_of_exists_bot hbot1]
    exact fun _ ↦ bot_le

/-- A function and its convex closure have the same infimum. -/
lemma iInf_convexFunctionClosure_eq {n : Nat} (f : (Fin n → Real) → EReal) :
    iInf (fun x => f x) = iInf (fun x => convexFunctionClosure f x) := by
  classical
  by_cases hbot : ∀ x, f x ≠ (⊥ : EReal)
  · refine le_antisymm (le_iInf fun x ↦ ?_) (iInf_mono (convexFunctionClosure_le_self f))
    rw [(epigraph_convexFunctionClosure_eq_closure_epigraph f hbot).2 x]
    exact Filter.iInf_le_liminf
  · push Not at hbot
    obtain ⟨x, hx⟩ := hbot
    have hInf_le : iInf (fun y => f y) ≤ (⊥ : EReal) := by
      simpa only [hx] using iInf_le f x
    calc
      iInf (fun y => f y) = (⊥ : EReal) := le_bot_iff.mp hInf_le
      _ = iInf (fun y => convexFunctionClosure f y) := by
        rw [convexFunctionClosure_eq_bot_of_exists_bot ⟨x, hx⟩]
        simp

/-- If a nonnegative function is zero on a set and top outside its closure, then its convex
closure is zero everywhere on the closure of the set and top outside it. -/
theorem convexFunctionClosure_eq_zero_on_closure_and_top {n : Nat}
    {s : Set (Fin n → Real)} (f : (Fin n → Real) → EReal)
    (h0 : ∀ x ∈ s, f x = (0 : EReal))
    (hInf : ∀ x ∉ closure s, f x = (⊤ : EReal))
    (hnonneg : ∀ x, (0 : EReal) ≤ f x) :
    (∀ x ∈ closure s, convexFunctionClosure f x = (0 : EReal)) ∧
      (∀ x ∉ closure s, convexFunctionClosure f x = (⊤ : EReal)) := by
  have hbot : ∀ x, f x ≠ (⊥ : EReal) := by
    intro x hx
    have hle : (0 : EReal) ≤ (⊥ : EReal) := by
      simpa only [hx] using hnonneg x
    exact EReal.zero_ne_bot (le_bot_iff.mp hle)
  have hliminf := (epigraph_convexFunctionClosure_eq_closure_epigraph f hbot).2
  constructor
  · intro x hx
    rw [hliminf x]
    exact ERealFunction.liminf_eq_const_of_mem_closure f h0 hnonneg hx
  · intro x hx
    rw [hliminf x]
    exact ERealFunction.liminf_eq_const_outside_closure f hInf hx

/-- For two functions that avoid bottom, equality of the closures of their
real-height epigraphs implies equality of their convex closures. -/
lemma convexFunctionClosure_eq_of_epigraph_closure_eq {n : Nat}
    {f g : (Fin n → Real) → EReal} (hbf : ∀ x, f x ≠ (⊥ : EReal))
    (hbg : ∀ x, g x ≠ (⊥ : EReal))
    (hcl :
      closure (epigraph (S := (Set.univ : Set (Fin n → Real))) f) =
        closure (epigraph (S := (Set.univ : Set (Fin n → Real))) g)) :
    convexFunctionClosure f = convexFunctionClosure g := by
  have h :
      epigraph Set.univ (convexFunctionClosure f) =
        epigraph Set.univ (convexFunctionClosure g) :=
    (epigraph_convexFunctionClosure_eq_closure_epigraph f hbf).1.trans
      (hcl.trans (epigraph_convexFunctionClosure_eq_closure_epigraph g hbg).1.symm)
  rw [epigraph_univ_eq_realEpigraph, epigraph_univ_eq_realEpigraph] at h
  exact le_antisymm (realEpigraph_subset_realEpigraph_iff.mp h.symm.subset)
    (realEpigraph_subset_realEpigraph_iff.mp h.subset)

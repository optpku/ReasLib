/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Analysis.Convex.FunctionOn
public import ReasLib.Analysis.Convex.ExtendedIndicator
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Proper convex functions on a set

An extended-real function is proper convex on a set if its real-height epigraph
over that set is convex and nonempty and the function never takes negative
infinity there. Equivalently, a convex function is proper if its effective domain
is nonempty and all values on that domain are finite. Taking real values on the
effective domain then gives an ordinary convex function.

Examples include norms, finite constants, and indicators of nonempty convex sets.
The module also relates proper convexity defined by the epigraph to the
convex-combination inequality and treats restriction to the nonempty interior of
the effective domain.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 4 and 5.
-/

@[expose] public section

/-- A function is proper convex on `S` when its epigraph over `S` is convex and nonempty
and its values on `S` avoid `⊥`. The latter condition excludes vertical lines from the epigraph. -/
def ProperConvexFunctionOn {n : Nat} (S : Set (Fin n -> Real))
    (f : (Fin n -> Real) -> EReal) : Prop :=
  ConvexFunctionOn S f ∧ Set.Nonempty (epigraph S f) ∧
    ∀ x ∈ S, f x ≠ (⊥ : EReal)

/-- A proper convex function on `univ` is strictly above `⊥` everywhere. -/
lemma properConvexFunctionOn_univ_imp_bot_lt {n : Nat}
    {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    ∀ x, (⊥ : EReal) < f x := by
  intro x
  have hnotbot : f x ≠ (⊥ : EReal) := hf.2.2 x (by simp)
  exact (bot_lt_iff_ne_bot).2 hnotbot

/-- A convex function on `S` is proper exactly when its effective domain is nonempty
and its values there are finite. On the whole space this describes a finite convex
function on a nonempty convex domain extended by `⊤` outside that domain. -/
lemma properConvexFunctionOn_iff_effectiveDomain_nonempty_finite {n : Nat}
    (S : Set (Fin n -> Real)) (f : (Fin n -> Real) -> EReal) :
    ProperConvexFunctionOn S f ↔
      (ConvexFunctionOn S f ∧ Set.Nonempty (effectiveDomain S f) ∧
        ∀ x ∈ effectiveDomain S f, f x ≠ (⊥ : EReal) ∧ f x ≠ (⊤ : EReal)) := by
  constructor
  · intro hproper
    rcases hproper with ⟨hconv, hne_epi, hbot⟩
    refine ⟨hconv, ?_, ?_⟩
    · exact
        (nonempty_epigraph_iff_nonempty_effectiveDomain (S := S) (f := f)).1 hne_epi
    · intro x hx
      have hxS : x ∈ S := (effectiveDomain_subset (S := S) (f := f)) hx
      have hbotx : f x ≠ (⊥ : EReal) := hbot x hxS
      have htopx : f x ≠ (⊤ : EReal) := mem_effectiveDomain_imp_ne_top (S := S) (f := f) hx
      exact ⟨hbotx, htopx⟩
  · intro h
    rcases h with ⟨hconv, hne_dom, hfinite⟩
    refine ⟨hconv, ?_, ?_⟩
    · rcases hne_dom with ⟨x, hx⟩
      rcases hx with ⟨μ, hμ⟩
      exact ⟨(x, μ), hμ⟩
    · intro x hxS
      by_cases hx_dom : x ∈ effectiveDomain S f
      · exact (hfinite x hx_dom).1
      · exact not_mem_effectiveDomain_imp_ne_bot (S := S) (f := f) hxS hx_dom

/-- A convex function which is not proper is improper. -/
def ImproperConvexFunctionOn {n : Nat} (S : Set (Fin n -> Real))
    (f : (Fin n -> Real) -> EReal) : Prop :=
  ConvexFunctionOn S f ∧ ¬ ProperConvexFunctionOn S f

/-- The norm on the finite real coordinate space is a proper convex function on `Set.univ`. -/
lemma properConvexFunctionOn_norm {n : Nat} :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → Real))
      (fun x => ((‖x‖ : Real) : EReal)) := by
  have hconv_real :
      ConvexOn ℝ (Set.univ : Set (Fin n → Real)) (fun x => ‖x‖) := by
    simpa using
      (convexOn_univ_norm : ConvexOn ℝ (Set.univ : Set (Fin n → Real)) (norm))
  have hconv :
      ConvexFunctionOn (Set.univ : Set (Fin n → Real))
        (fun x => ((‖x‖ : Real) : EReal)) :=
    convexFunctionOn_of_convexOn_real (S := (Set.univ : Set (Fin n → Real))) hconv_real
  have hne :
      Set.Nonempty
        (epigraph (Set.univ : Set (Fin n → Real))
          (fun x => ((‖x‖ : Real) : EReal))) := by
    refine ⟨((0 : Fin n → Real), 0), ?_⟩
    have hle : ((‖(0 : Fin n → Real)‖ : Real) : EReal) ≤ (0 : EReal) := by
      simp
    exact (mem_epigraph_univ_iff (f := fun x => ((‖x‖ : Real) : EReal))).2 hle
  have hnotbot :
      ∀ x ∈ (Set.univ : Set (Fin n → Real)),
        ((‖x‖ : Real) : EReal) ≠ (⊥ : EReal) := by
    intro x hx
    exact EReal.coe_ne_bot (‖x‖)
  exact ⟨hconv, hne, hnotbot⟩

/-- The extended indicator of a nonempty convex set is proper convex on the whole
real coordinate space. -/
lemma properConvexFunctionOn_extendedIndicator_of_convex_of_nonempty
    {n : Nat} {C : Set (Fin n → ℝ)} (hC : Convex ℝ C) (hCne : C.Nonempty) :
    ProperConvexFunctionOn Set.univ (extendedIndicator C) := by
  refine ⟨(convexFunctionOn_univ_iff_is_convex_function _).mpr
    ((extendedIndicator_convex_real_epigraph_iff_convex C).mpr hC), ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hCne
    exact ⟨(x, 0), (mem_epigraph_univ_iff (f := extendedIndicator C)).mpr
      (by rw [extendedIndicator_of_mem hx, EReal.coe_zero])⟩
  · intro x _
    by_cases hx : x ∈ C
    · simp [extendedIndicator_of_mem hx]
    · simp [extendedIndicator_of_not_mem hx]

/-- A finite constant function is proper convex on `Set.univ`. -/
lemma properConvexFunctionOn_const {n : Nat} (c : Real) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (fun _ => (c : EReal)) := by
  have hconv_real :
      ConvexOn ℝ (Set.univ : Set (Fin n → Real)) (fun _ => c) :=
    convexOn_const (c := c) (hs := convex_univ)
  have hconv :
      ConvexFunctionOn (Set.univ : Set (Fin n → Real)) (fun _ => (c : EReal)) :=
    convexFunctionOn_of_convexOn_real (S := Set.univ) hconv_real
  have hne_epi :
      Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) (fun _ => (c : EReal))) := by
    refine ⟨(0, c), ?_⟩
    refine ⟨?_, ?_⟩
    · change (0 : Fin n → Real) ∈ (Set.univ : Set (Fin n → Real))
      simp
    · simp
  have hnotbot :
      ∀ x ∈ (Set.univ : Set (Fin n → Real)), (c : EReal) ≠ (⊥ : EReal) := by
    intro x hx
    exact EReal.coe_ne_bot c
  exact ⟨hconv, hne_epi, hnotbot⟩

/-- For a nonempty convex set `C`, its extended indicator shifted by the real constant
`c` is convex on the whole coordinate space. -/
lemma convexFunctionOn_extendedIndicator_add_const {n : Nat} {C : Set (Fin n → ℝ)}
    (_hCne : C.Nonempty) (hCconv : Convex ℝ C) (c : ℝ) :
    ConvexFunctionOn Set.univ (fun x => extendedIndicator C x + (c : EReal)) := by
  rw [convexFunctionOn_univ_iff_is_convex_function]
  change Convex ℝ (realEpigraph (fun x => extendedIndicator C x + (c : EReal)))
  have hepi : realEpigraph (fun x => extendedIndicator C x + (c : EReal)) =
      C ×ˢ Set.Ici c := by
    ext ⟨x, t⟩
    rw [mem_realEpigraph, Set.mem_prod, Set.mem_Ici]
    by_cases hx : x ∈ C
    · simp [hx]
    · simp [hx]
  rw [hepi]
  exact hCconv.prod (convex_Ici c)

/-- From properness, there exists a point where the value is not `⊤`. -/
lemma exists_point_ne_top_of_proper {n : Nat} {f : (Fin n → Real) → EReal}
    (hproper : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f) :
    ∃ x, f x ≠ ⊤ := by
  rcases hproper with ⟨_, hne, _⟩
  rcases hne with ⟨p, hp⟩
  refine ⟨p.1, ?_⟩
  have hle : f p.1 ≤ (p.2 : EReal) := (mem_epigraph_univ_iff (f := f)).1 hp
  intro htop
  have hle' := hle
  rw [htop] at hle'
  exact (EReal.coe_lt_top p.2).not_ge hle'

/-- The singleton indicator plus a constant is a proper convex function on `Set.univ`. -/
lemma properConvexFunctionOn_extendedIndicator_add_const_singleton {n : Nat}
    (a : Fin n → Real) (c : Real) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → Real))
      (fun x => extendedIndicator ({a} : Set (Fin n → Real)) x + (c : EReal)) := by
  have hconv :
      ConvexFunctionOn (Set.univ : Set (Fin n → Real))
        (fun x => extendedIndicator ({a} : Set (Fin n → Real)) x + (c : EReal)) := by
    have hCne : ({a} : Set (Fin n → Real)).Nonempty := by
      simp
    have hCconv : Convex ℝ ({a} : Set (Fin n → Real)) := by
      simp
    simpa using (convexFunctionOn_extendedIndicator_add_const (C := {a}) hCne hCconv c)
  have hne_epi :
      Set.Nonempty
        (epigraph (Set.univ : Set (Fin n → Real))
          (fun x => extendedIndicator ({a} : Set (Fin n → Real)) x + (c : EReal))) := by
    refine ⟨(a, c), ?_⟩
    have :
        (fun x => extendedIndicator ({a} : Set (Fin n → Real)) x + (c : EReal)) a ≤
          (c : EReal) := by
      simp [extendedIndicator_singleton_add_const_apply]
    exact
      (mem_epigraph_univ_iff
        (f := fun x => extendedIndicator ({a} : Set (Fin n → Real)) x + (c : EReal))).2 this
  have hnotbot :
      ∀ x ∈ (Set.univ : Set (Fin n → Real)),
        extendedIndicator ({a} : Set (Fin n → Real)) x + (c : EReal) ≠ (⊥ : EReal) := by
    intro x hx
    by_cases hx' : x = a
    · subst x
      rw [extendedIndicator_singleton_add_const_apply]
      exact EReal.coe_ne_bot c
    · have hxC : x ∉ ({a} : Set (Fin n → Real)) := by
        simpa only [Set.mem_singleton_iff] using hx'
      rw [extendedIndicator_of_not_mem hxC, EReal.top_add_of_ne_bot (EReal.coe_ne_bot c)]
      exact top_ne_bot
  exact ⟨hconv, hne_epi, hnotbot⟩

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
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

/-- Proper convexity implies the effective domain is nonempty. -/
lemma properConvexFunctionOn_effectiveDomain_nonempty {n : Nat}
    {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    Set.Nonempty (effectiveDomain (Set.univ : Set (Fin n → Real)) f) := by
  exact ((properConvexFunctionOn_iff_effectiveDomain_nonempty_finite _ f).1 hf).2.1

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

/-- If a function is proper convex on `C`, then the base set `C` is nonempty. -/
lemma properConvexFunctionOn_nonempty {n : Nat} {C : Set (Fin n → Real)}
    {f : (Fin n → Real) → EReal} (hf : ProperConvexFunctionOn C f) : C.Nonempty := by
  rcases hf.2.1 with ⟨p, hp⟩
  exact ⟨p.1, hp.1⟩

/-- Proper convexity on the whole space gives real-valued convexity on `Set.univ`. -/
lemma convexOn_real_of_convexFunctionOn_ereal_univ {n : Nat} {C : Set (Fin n → Real)}
    {f : (Fin n → Real) → Real} (hC : C = Set.univ)
    (hf : ProperConvexFunctionOn C (fun x => (f x : EReal))) :
    ConvexOn ℝ (Set.univ : Set (Fin n → Real)) f := by
  classical
  have hconvE : ConvexFunctionOn (Set.univ : Set (Fin n → Real)) (fun x => (f x : EReal)) := by
    simpa [hC] using hf.1
  have hnotbot :
      ∀ x ∈ (Set.univ : Set (Fin n → Real)), (fun x => (f x : EReal)) x ≠ (⊥ : EReal) := by
    intro x hx
    have hx' : x ∈ C := by simp [hC]
    exact hf.2.2 x hx'
  have hseg :
      ∀ x ∈ (Set.univ : Set (Fin n → Real)), ∀ y ∈ (Set.univ : Set (Fin n → Real)),
        ∀ t : Real, 0 < t → t < 1 →
          (f ((1 - t) • x + t • y) : EReal) ≤
            ((1 - t : Real) : EReal) * f x + ((t : Real) : EReal) * f y := by
    have hconv_seg :=
      (convexFunctionOn_iff_segment_inequality
        (C := (Set.univ : Set (Fin n → Real)))
        (f := fun x => (f x : EReal))
        (hC := convex_univ) (hnotbot := hnotbot)).1 hconvE
    intro x hx y hy t ht0 ht1
    simpa using (hconv_seg x hx y hy t ht0 ht1)
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  by_cases hb0 : b = 0
  · subst hb0
    have ha' : a = 1 := by linarith
    subst ha'
    simp
  by_cases hb1 : b = 1
  · subst hb1
    have ha' : a = 0 := by linarith
    subst ha'
    simp
  have hb0' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hb1' : b < 1 := by
    have hb_le : b ≤ 1 := by linarith
    exact lt_of_le_of_ne hb_le hb1
  have hseg' := hseg x (by simp) y (by simp) b hb0' hb1'
  have hseg'' :
      (f ((1 - b) • x + b • y) : EReal) ≤
        ((1 - b) * f x + b * f y : Real) := by
    have hrhs :
        ((1 - b : Real) : EReal) * f x + ((b : Real) : EReal) * f y =
          ((1 - b) * f x + b * f y : Real) := by
      simp [EReal.coe_mul, EReal.coe_add, add_comm]
    simpa [hrhs] using hseg'
  have hreal :
      f ((1 - b) • x + b • y) ≤ (1 - b) * f x + b * f y :=
    (EReal.coe_le_coe_iff).1 hseg''
  have ha' : a = 1 - b := by linarith
  subst ha'
  simpa using hreal

/-- A finite convex function on `ℝ^n` yields a proper convex `EReal`-valued function on `univ`
by coercing to `EReal` (after viewing `Fin n → ℝ` as `ℝ^n` via `WithLp.toLp`). -/
lemma ConvexOn.properConvexFunctionOn_coe_comp_toLp {n : ℕ}
    {f : EuclideanSpace Real (Fin n) → Real}
    (hf : ConvexOn ℝ (Set.univ : Set (EuclideanSpace Real (Fin n))) f) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → Real))
      (fun x : Fin n → Real => (f (WithLp.toLp (p := 2) x) : EReal)) := by
  let A : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap
  have hconv : ConvexOn ℝ (Set.univ : Set (Fin n → ℝ)) (f ∘ A) := by
    simpa only [Set.preimage_univ] using hf.comp_linearMap A
  refine ⟨convexFunctionOn_of_convexOn_real hconv, ?_, ?_⟩
  · refine ⟨(0, f (WithLp.toLp (p := 2) 0)), mem_epigraph_univ_iff.mpr ?_⟩
    exact le_rfl
  · intro x _
    exact EReal.coe_ne_bot _

/-- A proper convex function on `ℝ^n` has a point where it takes a finite real value. -/
lemma properConvexFunctionOn_exists_finite_point {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    ∃ x0 : Fin n → Real, ∃ r0 : Real, f x0 = (r0 : EReal) := by
  obtain ⟨_, ⟨x, hx⟩, hfinite⟩ :=
    (properConvexFunctionOn_iff_effectiveDomain_nonempty_finite _ f).mp hf
  exact ⟨x, (f x).toReal, (EReal.coe_toReal (hfinite x hx).2 (hfinite x hx).1).symm⟩

/-- The `Real`-valued function `x ↦ (f x).toReal` is convex on the effective domain
of a proper convex function `f`. -/
lemma convexOn_toReal_effectiveDomain {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    ConvexOn ℝ (effectiveDomain (Set.univ : Set (Fin n → Real)) f) (fun x => (f x).toReal) := by
  obtain ⟨hconv, _, hfinite⟩ :=
    (properConvexFunctionOn_iff_effectiveDomain_nonempty_finite _ f).mp hf
  exact convexOn_toReal_on_affine_of_finite hconv (effectiveDomain_convex hconv) hfinite

namespace ReasLib

/-- A proper Jensen-convex function avoids `⊥`, has a value below `⊤`, and satisfies
the convex-combination inequality for all nonnegative real weights summing to one. -/
def IsJensenProperConvex {F : Type*} [AddCommGroup F] [Module ℝ F] (f : F → EReal) : Prop :=
  ((∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤) ∧
    ∀ ⦃x y : F⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y

/-- A proper Jensen-convex function on real coordinates is proper convex on the whole
space in the epigraph sense. -/
lemma properConvexFunctionOn_univ_of_jensen
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : IsJensenProperConvex f) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f := by
  have hnotBot : ∀ x : Fin n → Real, f x ≠ (⊥ : EReal) := hf.1.1
  have hconvE := hf.2
  have hconvOn : ConvexFunctionOn (Set.univ : Set (Fin n → Real)) f := by
    refine
      (convexFunctionOn_iff_segment_inequality
        (C := (Set.univ : Set (Fin n → Real))) (f := f) convex_univ
        (by
          intro x hx
          simpa using hnotBot x)).2 ?_
    intro x hx y hy t ht0 ht1
    -- The Jensen-style convexity in the hypothesis is exactly the segment inequality.
    simpa [smul_eq_mul, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      hconvE (x := x) (y := y) (a := 1 - t) (b := t) (by linarith) (le_of_lt ht0) (by ring)
  refine ⟨hconvOn, ?_, ?_⟩
  · rcases hf.1.2 with ⟨x0, hx0Top⟩
    -- A finite point of `f` gives a concrete epigraph point.
    refine ⟨(x0, (f x0).toReal), ?_⟩
    exact
      (mem_epigraph_univ_iff (f := f) (x := x0) (μ := (f x0).toReal)).2
        (EReal.le_coe_toReal hx0Top)
  · intro x hx
    -- Properness rules out the forbidden value `⊥` everywhere.
    simpa using hnotBot x

/-- A proper Jensen-convex function is proper convex on the interior of its effective
domain when that interior is nonempty. -/
lemma properConvexFunctionOn_interior_domain
    {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf : IsJensenProperConvex f) :
    let C : Set (Fin n → ℝ) := interior (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)
    C.Nonempty → ProperConvexFunctionOn C f := by
  intro C hCne
  have hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f :=
    properConvexFunctionOn_univ_of_jensen (f := f) hf
  have hConvex : Convex ℝ C := (effectiveDomain_convex hproper.1).interior
  have hconvOnUnivSeg :
      ∀ x ∈ (Set.univ : Set (Fin n → ℝ)), ∀ y ∈ (Set.univ : Set (Fin n → ℝ)), ∀ t : ℝ,
        0 < t → t < 1 →
          f ((1 - t) • x + t • y) ≤
            ((1 - t : ℝ) : EReal) * f x + ((t : ℝ) : EReal) * f y := by
    -- We reuse the global segment inequality on `univ`.
    refine
      (convexFunctionOn_iff_segment_inequality
        (C := (Set.univ : Set (Fin n → ℝ))) (f := f) convex_univ ?_).1 hproper.1
    intro x hx
    simpa using hproper.2.2 x hx
  have hconvOnC : ConvexFunctionOn C f := by
    -- Restrict the same segment inequality to the convex interior domain.
    refine
      (convexFunctionOn_iff_segment_inequality
        (C := C) (f := f) hConvex ?_).2 ?_
    · intro x hx
      simpa using hproper.2.2 x (by simp)
    · intro x hx y hy t ht0 ht1
      simpa using hconvOnUnivSeg x (by simp) y (by simp) t ht0 ht1
  refine ⟨hconvOnC, ?_, ?_⟩
  · rcases hCne with ⟨x, hx⟩
    rcases interior_subset hx with ⟨μ, hμ⟩
    -- A point of `C` provides a concrete epigraph point over `C`.
    exact ⟨(x, μ), ⟨hx, hμ.2⟩⟩
  · intro x hx
    -- Properness still rules out `⊥` on the restricted domain.
    simpa using hproper.2.2 x (by simp)

end ReasLib

namespace ERealConvex

/-- If a proper convex function equals the sum of a nowhere-bottom function and the extended
indicator of an affine subspace, that subspace is nonempty. A point in the epigraph gives
a finite upper bound and thus belongs to the affine subspace. -/
lemma exists_mem_affineSubspace_of_proper_of_eq_indicator {n : Nat}
    {f r : (Fin n → Real) → EReal} {M : AffineSubspace ℝ (Fin n → Real)}
    (hfprop : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    (hr_ne_bot : ∀ x : Fin n → Real, r x ≠ (⊥ : EReal))
    (hfEq : f = fun x => r x + extendedIndicator (M : Set (Fin n → Real)) x) :
    ∃ a : Fin n → Real, a ∈ M := by
  obtain ⟨⟨x, μ⟩, hp⟩ := hfprop.2.1
  have hle : f x ≤ (μ : EReal) := hp.2
  have hfinite : (r + extendedIndicator (M : Set (Fin n → Real))) x < ⊤ := by
    change r x + extendedIndicator (M : Set (Fin n → Real)) x < ⊤
    rw [← congrFun hfEq x]
    exact hle.trans_lt (EReal.coe_lt_top μ)
  exact ⟨x, mem_of_add_extendedIndicator_lt_top r (M : Set (Fin n → Real)) hr_ne_bot hfinite⟩

end ERealConvex

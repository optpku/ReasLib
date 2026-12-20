/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen, Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Wanli Ma, Yunxi Duan
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.Extr

/-!
# Extended-real-valued functions

Real-valued functions lift pointwise to `EReal` or to the subtype
`]-∞, +∞]`. An everywhere finite function is recovered by lifting its
`toReal` values. For functions with values in `]-∞, +∞]`, the real range
collects their finite values, and a function on real inputs can be
extended to send `+∞` to `+∞`.

Real-height epigraphs encode the reverse of pointwise order by inclusion.
The file also defines the real graph and the strict and nonstrict
real-threshold sublevel sets. Intersecting all nonstrict real sublevels
gives the set where the function takes the value `⊥`. For a real-valued
function, equality of its extended-real supremum with a value at a point
characterizes global maximizers.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2017), Chapters 1, 8, and 9.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic
  Course* (2004), Chapter 3, for the real-part construction.
* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 5,
  for the finite-value lift in the infimal convolution application.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 15,
  for the use of nonnegative extended-real functions.
-/

@[expose] public section

universe u

namespace Function

variable {E : Type u}

/-- A pointwise nonnegative extended-real-valued function never takes the value `⊥`. -/
theorem forall_ne_bot_of_nonneg {f : E → EReal} (hf : ∀ x, 0 ≤ f x) :
    ∀ x, f x ≠ ⊥ :=
  fun x ↦ ne_bot_of_gt (EReal.bot_lt_zero.trans_le (hf x))

/-- The canonical extended-real-valued lift of a real-valued potential. -/
abbrev toEReal (ω : E → ℝ) : E → EReal :=
  Real.toEReal ∘ ω

/-- Evaluating the canonical extended-real-valued lift of a real-valued potential. -/
@[simp] theorem toEReal_apply (ω : E → ℝ) (x : E) :
    ω.toEReal x = ω x :=
  rfl

/-- An everywhere finite extended-real function is the canonical `toEReal` lift of its real part. -/
theorem eq_toEReal_toReal_of_realValued
    (g : E → EReal) (hreal : ∀ x, ∃ r : ℝ, g x = (r : EReal)) :
    g = (fun x ↦ (g x).toReal).toEReal := by
  -- Normalize each pointwise value by ruling out both infinite endpoints.
  funext x
  rcases hreal x with ⟨r, hr⟩
  have hx_ne_top : g x ≠ ⊤ := by
    rw [hr]
    exact EReal.coe_ne_top r
  have hx_ne_bot : g x ≠ ⊥ := by
    rw [hr]
    exact EReal.coe_ne_bot r
  -- Finite `EReal` values are unchanged by `toReal` followed by coercion back to `EReal`.
  simpa [Function.toEReal] using (EReal.coe_toReal hx_ne_top hx_ne_bot).symm

/-- The lift of a real-valued function to `]-∞,+∞]`, where every value is finite. -/
noncomputable def toERealIoi (f : E → ℝ) : E → Set.Ioi (⊥ : EReal) :=
  fun x ↦ ⟨f.toEReal x, EReal.bot_lt_coe (f x)⟩

/-- Coercing the value of the subtype lift to `EReal` recovers the original real value. -/
@[simp] theorem toERealIoi_apply (f : E → ℝ) (x : E) :
    (f.toERealIoi x : EReal) = (f x : EReal) :=
  rfl

/-- Forgetting the pointwise bottom-exclusion witness gives the underlying `EReal`-valued map. -/
abbrev asEReal (f : E → Set.Ioi (⊥ : EReal)) : E → EReal :=
  fun x ↦ (f x : EReal)

/-- Evaluating the underlying map coerces the subtype value to `EReal`. -/
@[simp] theorem asEReal_apply (f : E → Set.Ioi (⊥ : EReal)) (x : E) :
    f.asEReal x = (f x : EReal) :=
  rfl

end Function

namespace ERealFunction

variable {H : Type u}

/-- The real values attained by an `]-∞,+∞]`-valued function. -/
def realRange (f : H → Set.Ioi (⊥ : EReal)) : Set ℝ :=
  ((↑) : ℝ → EReal) ⁻¹' Set.range fun x ↦ (f x : EReal)

/-- A real number belongs to `realRange f` exactly when `f` attains that real value. -/
theorem mem_realRange_iff (f : H → Set.Ioi (⊥ : EReal)) (t : ℝ) :
    t ∈ realRange f ↔ ∃ x, (f x : EReal) = t := by
  simp only [realRange, Set.mem_preimage, Set.mem_range]

/-- The `EReal`-valued extension of a function `φ : ℝ → ]-∞,+∞]` to `]-∞,+∞]` obtained by
sending `+∞` to `+∞`. -/
noncomputable def extendTop (φ : ℝ → Set.Ioi (⊥ : EReal))
    (x : Set.Ioi (⊥ : EReal)) : EReal :=
  EReal.rec (motive := fun t ↦ (⊥ : EReal) < t → EReal)
    (fun h ↦ (lt_irrefl (⊥ : EReal) h).elim) (fun r _ ↦ (φ r : EReal))
    (fun _ ↦ ⊤) (x : EReal) x.property

/-- On finite real inputs, `extendTop φ` agrees with `φ`. -/
@[simp] theorem extendTop_apply_coe (φ : ℝ → Set.Ioi (⊥ : EReal)) (r : ℝ) :
    extendTop φ ⟨(r : EReal), EReal.bot_lt_coe r⟩ = φ r :=
  rfl

/-- At `+∞`, `extendTop φ` takes the value `+∞`. -/
@[simp] theorem extendTop_apply_top (φ : ℝ → Set.Ioi (⊥ : EReal)) :
    extendTop φ ⟨(⊤ : EReal), Set.mem_Ioi.mpr bot_lt_top⟩ = ⊤ :=
  rfl

/-- At a finite input `x`, the top extension evaluates `φ` at the real value of `x`. -/
theorem extendTop_apply_of_lt_top (φ : ℝ → Set.Ioi (⊥ : EReal))
    {x : Set.Ioi (⊥ : EReal)} (hx : (x : EReal) < ⊤) :
    extendTop φ x = φ ((x : EReal).toReal) := by
  have hreal : x = ⟨(((x : EReal).toReal : ℝ) : EReal), EReal.bot_lt_coe _⟩ :=
    Subtype.ext (EReal.coe_toReal (ne_of_lt hx) (ne_of_gt x.property)).symm
  exact (congrArg (extendTop φ) hreal).trans (extendTop_apply_coe φ _)

/-- The `EReal`-valued top extension still takes values in `]-∞,+∞]`. -/
theorem extendTop_mem_Ioi_bot (φ : ℝ → Set.Ioi (⊥ : EReal))
    (x : Set.Ioi (⊥ : EReal)) : extendTop φ x ∈ Set.Ioi (⊥ : EReal) := by
  by_cases htop : (x : EReal) = ⊤
  · have hx : x = ⟨(⊤ : EReal), Set.mem_Ioi.mpr bot_lt_top⟩ := Subtype.ext htop
    rw [hx, extendTop_apply_top]
    exact Set.mem_Ioi.mpr bot_lt_top
  · rw [extendTop_apply_of_lt_top φ (lt_top_iff_ne_top.mpr htop)]
    exact (φ ((x : EReal).toReal)).property

end ERealFunction

@[expose] public section

open Set

/-- The finite real part of an extended-real-valued function, extended by `0` at `±∞`. -/
abbrev extendedRealRealPart {X : Type u} (f : X → EReal) : X → ℝ :=
  EReal.toReal ∘ f

/-- Evaluating `extendedRealRealPart` simply applies `EReal.toReal` to `f x`. -/
@[simp] theorem extendedRealRealPart_eq_toReal {X : Type u} {f : X → EReal} {x : X} :
    extendedRealRealPart f x = (f x).toReal :=
  rfl

section

variable {X : Type u}

/-- The real-height epigraph of an extended-real-valued function. -/
def realEpigraph (f : X → EReal) : Set (X × ℝ) :=
  {p | f p.1 ≤ (p.2 : EReal)}

/-- A point belongs to the real-height epigraph exactly when its height bounds the function. -/
@[simp] theorem mem_realEpigraph {f : X → EReal} {x : X} {y : ℝ} :
    (x, y) ∈ realEpigraph f ↔ f x ≤ (y : EReal) :=
  Iff.rfl

/-- Inclusion of real-height epigraphs reverses the pointwise order on extended-real functions. -/
theorem realEpigraph_subset_realEpigraph_iff {f g : X → EReal} :
    realEpigraph f ⊆ realEpigraph g ↔ g ≤ f := by
  constructor
  · intro hs x
    by_contra! hx
    obtain ⟨r, hf, hg⟩ := EReal.lt_iff_exists_real_btwn.mp hx
    exact hg.not_ge (mem_realEpigraph.mp (hs (mem_realEpigraph.mpr hf.le)))
  · intro h p hp
    exact (h p.1).trans hp

/-- The real-valued graph of an extended-real-valued function. -/
def realGraph (f : X → EReal) : Set (X × ℝ) :=
  {p | f p.1 = (p.2 : EReal)}

/-- Membership in the real-valued graph is equality with the function value. -/
@[simp] theorem mem_realGraph {f : X → EReal} {x : X} {y : ℝ} :
    (x, y) ∈ realGraph f ↔ f x = (y : EReal) :=
  Iff.rfl

/-- The sublevel set of an extended-real-valued function at a real threshold. -/
def realSublevelSet (f : X → EReal) (a : ℝ) : Set X :=
  f ⁻¹' Set.Iic (a : EReal)

/-- Membership in a real sublevel set is boundedness by its threshold. -/
@[simp] theorem mem_realSublevelSet {f : X → EReal} {a : ℝ} {x : X} :
    x ∈ realSublevelSet f a ↔ f x ≤ (a : EReal) :=
  Iff.rfl

/-- The strict sublevel set of an extended-real-valued function at a real threshold. -/
def strictRealSublevelSet (f : X → EReal) (a : ℝ) : Set X :=
  f ⁻¹' Set.Iio (a : EReal)

/-- Membership in a strict real sublevel set is strict boundedness by its threshold. -/
@[simp] theorem mem_strictRealSublevelSet {f : X → EReal} {a : ℝ} {x : X} :
    x ∈ strictRealSublevelSet f a ↔ f x < (a : EReal) :=
  Iff.rfl

/-- The strict negative sublevel set of an extended-real-valued function is contained in its
nonpositive sublevel set. -/
theorem strictRealSublevelSet_zero_subset_realSublevelSet (f : X → EReal) :
    strictRealSublevelSet f 0 ⊆ realSublevelSet f 0 := by
  intro x hx
  rw [mem_strictRealSublevelSet] at hx
  rw [mem_realSublevelSet]
  exact le_of_lt hx

/-- The real-height epigraph is the preimage of the canonical `EReal` epigraph under the
height inclusion `ℝ → EReal`. -/
theorem realEpigraph_eq_preimage_epigraph (f : X → EReal) :
    realEpigraph f =
      (fun p : X × ℝ ↦ (p.1, (p.2 : EReal))) ⁻¹' {p : X × EReal | f p.1 ≤ p.2} := by
  ext p
  rfl


/-- The bottom sublevel set of an extended-real-valued function is the intersection of all
its real-threshold sublevel sets. -/
lemma preimage_Iic_bot_eq_iInter_realSublevelSets (f : X → EReal) :
    f ⁻¹' Iic (⊥ : EReal) = ⋂ a : ℝ, f ⁻¹' Iic (a : EReal) := by
  ext x
  constructor
  · intro hx
    -- A point below `⊥` is below every real threshold.
    simp only [mem_preimage, mem_Iic, mem_iInter]
    intro a
    exact hx.trans bot_le
  · intro hx
    -- If `f x` were strictly above `⊥`, a real number would lie below it.
    simp only [mem_preimage, mem_Iic, mem_iInter] at hx ⊢
    by_contra hbot
    have hlt : (⊥ : EReal) < f x := lt_of_not_ge hbot
    rcases EReal.lt_iff_exists_real_btwn.1 hlt with ⟨a, -, ha⟩
    exact (not_le_of_gt ha) (hx a)

end

/-- The extended-real supremum of a real-valued range equals the value at a point
exactly when that point is a global maximizer. -/
public lemma erealSsupCoeRangeEq_iff_isMaxOn {E : Type u} (φ : E → ℝ) (x : E) :
    sSup (Set.range fun z : E ↦ ((φ z : ℝ) : EReal)) = (φ x : EReal) ↔
      IsMaxOn φ Set.univ x := by
  -- Translate the supremum identity into the pointwise order condition on all arguments.
  rw [isMaxOn_univ_iff]
  constructor
  · intro hs z
    have hz : ((φ z : ℝ) : EReal) ≤ sSup (Set.range fun w : E ↦ ((φ w : ℝ) : EReal)) :=
      le_sSup (Set.mem_range_self z)
    rw [hs] at hz
    exact EReal.coe_le_coe_iff.mp hz
  · intro hx
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨z, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (hx z)
    · exact le_sSup (Set.mem_range_self x)

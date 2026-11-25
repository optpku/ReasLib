module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.Extr

@[expose] public section

universe u

namespace Function

variable {E : Type u}

/-- The canonical extended-real-valued lift of a real-valued potential. -/
abbrev toEReal (ω : E → ℝ) : E → EReal :=
  Real.toEReal ∘ ω

/-- Evaluating the canonical extended-real-valued lift of a real-valued potential. -/
@[simp] theorem toEReal_apply (ω : E → ℝ) (x : E) :
    ω.toEReal x = ω x :=
  rfl


end Function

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

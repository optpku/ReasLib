/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Instances.Real.Lemmas

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Set.Monotone
public import Mathlib.Data.Set.Countable
import Mathlib.Data.Rat.Encodable
public import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intervals in the order topology

Open intervals form a basis in linear orders without endpoints. In densely
ordered spaces, the file computes the interior of the complement of a
half-open interval and gives the dense inclusion of an open interval into
its closure.

For real intervals, the file develops continuous extension by zero, local
invertibility and monotone inverse branches, and one-sided approximation.
It also constructs a countable subset of each real interval that approaches
every point from at or above it, and gives lemmas for passing inequalities
to endpoints. Opposite one-sided limits force the corresponding endpoints
of nested pointwise bands to agree on an open interval.

## References

* Terence Tao, *Analysis II*, Chapter 1, Section 2, Chapter 3, Section 8,
  and Chapter 6, Section 7.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapter 1.
* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 3, Sections 4 and 6,
  and Chapter 4, Section 4.
* Amir Beck, *First-Order Methods in Optimization*, Chapter 5.
* Yurii Nesterov, *Smooth minimization of non-smooth functions*, Section 2.
-/

public section

/-- Open intervals with strictly ordered endpoints form a basis for the order topology
on a linear order with neither a minimum nor a maximum. -/
theorem TopologicalSpace.isTopologicalBasis_Ioo {α : Type*} [TopologicalSpace α]
    [LinearOrder α] [OrderTopology α] [NoMinOrder α] [NoMaxOrder α] :
    TopologicalSpace.IsTopologicalBasis {s : Set α | ∃ a b, a < b ∧ s = Set.Ioo a b} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro s ⟨a, b, hab, rfl⟩
    exact isOpen_Ioo
  · intro x s hx hs
    rcases mem_nhds_iff_exists_Ioo_subset.1 (hs.mem_nhds hx) with ⟨a, b, hxIoo, hIoo⟩
    exact ⟨Set.Ioo a b, ⟨a, b, hxIoo.1.trans hxIoo.2, rfl⟩, hxIoo, hIoo⟩

/-- For distinct endpoints in a densely ordered linear order with its order topology,
the interior of the complement of a half-open interval is the union of the two open rays. -/
theorem interior_compl_Ico {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] [DenselyOrdered α] {a b : α} (hab : a ≠ b) :
    interior ((Set.Ico a b)ᶜ) = Set.Iio a ∪ Set.Ioi b := by
  ext x
  simp [interior_compl, closure_Ico hab, Set.mem_Icc]
  by_cases ha : x < a
  · have ha' : ¬ a ≤ x := not_le_of_gt ha
    constructor
    · intro _
      exact Or.inl ha
    · intro _ hle
      exact (ha' hle).elim
  · have ha' : a ≤ x := le_of_not_gt ha
    constructor
    · intro hx
      exact Or.inr (hx ha')
    · intro hx _
      cases hx with
      | inl hlt => exact (ha hlt).elim
      | inr hgt => exact hgt

/-- A nonempty half-open interval is not open in a densely ordered linear order
with its order topology and no minimum. -/
theorem not_isOpen_Ico {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] [DenselyOrdered α] [NoMinOrder α] {a b : α} (hab : a < b) :
    ¬ IsOpen (Set.Ico a b) := by
  intro hopen
  have hmem : a ∈ interior (Set.Ico a b) := by
    rw [hopen.interior_eq]
    exact ⟨le_rfl, hab⟩
  rw [interior_Ico] at hmem
  exact (lt_irrefl a) hmem.1

/-- The clamped extension of an interval function vanishing at both endpoints is zero off the interval. -/
theorem Set.IccExtend_eq_zero_of_not_mem {a b : ℝ} (hab : a ≤ b)
    (f : Set.Icc a b → ℝ)
    (ha : f ⟨a, Set.left_mem_Icc.2 hab⟩ = 0)
    (hb : f ⟨b, Set.right_mem_Icc.2 hab⟩ = 0)
    {x : ℝ} (hx : x ∉ Set.Icc a b) : Set.IccExtend hab f x = 0 := by
  by_cases hxa : x < a
  · rw [Set.IccExtend_of_le_left hab f hxa.le, ha]
  · have hbx : b < x := lt_of_not_ge (fun hxb => hx ⟨le_of_not_gt hxa, hxb⟩)
    rw [Set.IccExtend_of_right_le hab f hbx.le, hb]

/-- Clamped extension agrees with zero extension for an interval function vanishing at both endpoints. -/
theorem Set.IccExtend_eq_zeroExtension {a b : ℝ} (hab : a ≤ b)
    (f : Set.Icc a b → ℝ)
    (ha : f ⟨a, Set.left_mem_Icc.2 hab⟩ = 0)
    (hb : f ⟨b, Set.right_mem_Icc.2 hab⟩ = 0) :
    Set.IccExtend hab f = (fun x => if h : x ∈ Set.Icc a b then f ⟨x, h⟩ else 0) := by
  funext x
  by_cases hx : x ∈ Set.Icc a b
  · simpa [hx] using Set.IccExtend_of_mem hab f hx
  · simp [hx, Set.IccExtend_eq_zero_of_not_mem hab f ha hb hx]

/-- Zero extension of a continuous real interval function is continuous when both endpoint values vanish. -/
theorem continuous_extension_by_zero_Icc {a b : ℝ} (hab : a ≤ b)
    (f : Set.Icc a b → ℝ) (hf : Continuous f)
    (ha : f ⟨a, Set.left_mem_Icc.2 hab⟩ = 0)
    (hb : f ⟨b, Set.right_mem_Icc.2 hab⟩ = 0) :
    let F : ℝ → ℝ := fun x => if h : x ∈ Set.Icc a b then f ⟨x, h⟩ else 0
    Continuous F := by
  change Continuous (fun x => if h : x ∈ Set.Icc a b then f ⟨x, h⟩ else 0)
  rw [← Set.IccExtend_eq_zeroExtension hab f ha hb]
  exact hf.Icc_extend'

/-- A function continuous at a real point maps some closed interval around the point
into any prescribed image neighborhood, with that interval inside any domain neighborhood. -/
theorem ContinuousAt.exists_Icc_subset_and_mapsTo
    (f : ℝ → ℝ) (I J : Set ℝ) (x0 : ℝ)
    (hcont : ContinuousAt f x0) (hI_nhds : I ∈ nhds x0)
    (hJ_nhds : J ∈ nhds (f x0)) :
    ∃ p q : ℝ,
      p < x0 ∧ x0 < q ∧
      Set.Icc p q ⊆ I ∧ Set.MapsTo f (Set.Icc p q) J := by
  have hpreJ_nhds : f ⁻¹' J ∈ nhds x0 := hcont.preimage_mem_nhds hJ_nhds
  have hInter_nhds : I ∩ (f ⁻¹' J) ∈ nhds x0 := Filter.inter_mem hI_nhds hpreJ_nhds
  obtain ⟨a, b, hx0_mem_Ioo, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hInter_nhds
  have hax0 : a < x0 := hx0_mem_Ioo.1
  have hx0b : x0 < b := hx0_mem_Ioo.2
  let p : ℝ := (a + x0) / 2
  let q : ℝ := (x0 + b) / 2
  have hap : a < p := by
    dsimp [p]
    linarith
  have hpx0 : p < x0 := by
    dsimp [p]
    linarith
  have hx0q : x0 < q := by
    dsimp [q]
    linarith
  have hqb : q < b := by
    dsimp [q]
    linarith
  have hIcc_subset_Ioo : Set.Icc p q ⊆ Set.Ioo a b := by
    intro x hx
    constructor
    · exact lt_of_lt_of_le hap hx.1
    · exact lt_of_le_of_lt hx.2 hqb
  have hIcc_subset_I : Set.Icc p q ⊆ I := by
    intro x hx
    exact (hab (hIcc_subset_Ioo hx)).1
  have hMaps_f : Set.MapsTo f (Set.Icc p q) J := by
    intro x hx
    exact (hab (hIcc_subset_Ioo hx)).2
  exact ⟨p, q, hpx0, hx0q, hIcc_subset_I, hMaps_f⟩

/-- The image of a closed real interval under a continuous strictly monotone or strictly
antitone map is a neighborhood of the image of each interior point. -/
lemma Real.image_Icc_mem_nhds_of_strictMonoOn_or_strictAntiOn
    (f : ℝ → ℝ) (p q x0 : ℝ)
    (hpx0 : p < x0)
    (hx0q : x0 < q)
    (hcontIcc : ContinuousOn f (Set.Icc p q))
    (horder : StrictMonoOn f (Set.Icc p q) ∨ StrictAntiOn f (Set.Icc p q)) :
    f '' Set.Icc p q ∈ nhds (f x0) := by
  have hpq : p ≤ q := le_of_lt (lt_trans hpx0 hx0q)
  have hp_mem : p ∈ Set.Icc p q := Set.left_mem_Icc.mpr hpq
  have hq_mem : q ∈ Set.Icc p q := Set.right_mem_Icc.mpr hpq
  have hx0_mem : x0 ∈ Set.Icc p q := ⟨le_of_lt hpx0, le_of_lt hx0q⟩
  rcases horder with hmono | hanti
  · have hImage : f '' Set.Icc p q = Set.Icc (f p) (f q) :=
      hcontIcc.image_Icc_of_monotoneOn hpq hmono.monotoneOn
    have hfp_lt_fx0 : f p < f x0 := hmono hp_mem hx0_mem hpx0
    have hfx0_lt_fq : f x0 < f q := hmono hx0_mem hq_mem hx0q
    have hNhds : Set.Icc (f p) (f q) ∈ nhds (f x0) := Icc_mem_nhds hfp_lt_fx0 hfx0_lt_fq
    simpa [hImage] using hNhds
  · have hImage : f '' Set.Icc p q = Set.Icc (f q) (f p) :=
      hcontIcc.image_Icc_of_antitoneOn hpq hanti.antitoneOn
    have hfq_lt_fx0 : f q < f x0 := hanti hx0_mem hq_mem hx0q
    have hfx0_lt_fp : f x0 < f p := hanti hp_mem hx0_mem hpx0
    have hNhds : Set.Icc (f q) (f p) ∈ nhds (f x0) := Icc_mem_nhds hfq_lt_fx0 hfx0_lt_fp
    simpa [hImage] using hNhds

/-- An inverse branch on the image of a strictly monotone or strictly antitone closed-interval
map is monotone or antitone, and its image is a neighborhood of each interior point. -/
lemma Real.inverse_orderOn_image_Icc_and_image_mem_nhds
    (f g : ℝ → ℝ) (I J : Set ℝ) (x0 p q : ℝ)
    (hpx0 : p < x0)
    (hx0q : x0 < q)
    (hIcc_subset_I : Set.Icc p q ⊆ I)
    (hMaps_f : Set.MapsTo f (Set.Icc p q) J)
    (hleft : ∀ ⦃x⦄, x ∈ I → f x ∈ J → g (f x) = x)
    (hright : Set.RightInvOn g f J)
    (horder : StrictMonoOn f (Set.Icc p q) ∨ StrictAntiOn f (Set.Icc p q)) :
    (MonotoneOn g (f '' Set.Icc p q) ∨ AntitoneOn g (f '' Set.Icc p q)) ∧
      g '' (f '' Set.Icc p q) ∈ nhds x0 := by
  let S : Set ℝ := f '' Set.Icc p q
  have hS_subset_J : S ⊆ J := by
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact hMaps_f hx
  have hRightInvOnS : Set.RightInvOn g f S := by
    intro y hy
    exact hright (hS_subset_J hy)
  have hMaps_g : Set.MapsTo g S (Set.Icc p q) := by
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hxI : x ∈ I := hIcc_subset_I hx
    have hxJ : f x ∈ J := hMaps_f hx
    have hgf : g (f x) = x := hleft hxI hxJ
    simpa [hgf] using hx
  have hmonoOrAnti : MonotoneOn g S ∨ AntitoneOn g S := by
    rcases horder with hmono | hanti
    · exact Or.inl (Function.monotoneOn_of_rightInvOn_of_mapsTo hmono.monotoneOn hRightInvOnS hMaps_g)
    · exact Or.inr (Function.antitoneOn_of_rightInvOn_of_mapsTo hanti.antitoneOn hRightInvOnS hMaps_g)
  have hImage_subset : g '' S ⊆ Set.Icc p q := by
    intro z hz
    rcases hz with ⟨y, hy, rfl⟩
    exact hMaps_g hy
  have hIcc_subset_image : Set.Icc p q ⊆ g '' S := by
    intro x hx
    have hxI : x ∈ I := hIcc_subset_I hx
    have hxJ : f x ∈ J := hMaps_f hx
    have hgf : g (f x) = x := hleft hxI hxJ
    refine ⟨f x, ?_, hgf⟩
    exact ⟨x, hx, rfl⟩
  have hImage_eq : g '' S = Set.Icc p q := Set.Subset.antisymm hImage_subset hIcc_subset_image
  have hImage_nhds : g '' S ∈ nhds x0 := by
    have hIcc_nhds : Set.Icc p q ∈ nhds x0 := Icc_mem_nhds hpx0 hx0q
    simpa [hImage_eq] using hIcc_nhds
  have hmonoOrAnti' : MonotoneOn g (f '' Set.Icc p q) ∨ AntitoneOn g (f '' Set.Icc p q) := by
    simpa [S] using hmonoOrAnti
  have hImage_nhds' : g '' (f '' Set.Icc p q) ∈ nhds x0 := by
    simpa [S] using hImage_nhds
  exact ⟨hmonoOrAnti', hImage_nhds'⟩

/-- A real function is locally invertible near a point when it is bijective between bounded
open intervals containing the point and its image. -/
def Real.LocallyInvertibleNear (f : ℝ → ℝ) (x0 : ℝ) : Prop :=
  ∃ a b c d : ℝ,
    a < x0 ∧ x0 < b ∧ c < f x0 ∧ f x0 < d ∧
    Set.BijOn f (Set.Ioo a b) (Set.Ioo c d)

/-- Local invertibility near a real point is equivalent to bijectivity between bounded
open intervals containing the point and its image. -/
theorem Real.locallyInvertibleNear_iff (f : ℝ → ℝ) (x0 : ℝ) :
    Real.LocallyInvertibleNear f x0 ↔
      ∃ a b c d : ℝ,
        a < x0 ∧ x0 < b ∧ c < f x0 ∧ f x0 < d ∧
        Set.BijOn f (Set.Ioo a b) (Set.Ioo c d) := by
  rfl

/-- The inclusion of a nonempty open interval into its closed interval is dense inducing
in a densely ordered linear order with its order topology. -/
theorem isDenseInducing_inclusion_Ioo_Icc {α : Type*} [TopologicalSpace α]
    [LinearOrder α] [OrderTopology α] [DenselyOrdered α] {a b : α} (h : a < b) :
    IsDenseInducing
      (Set.inclusion (Set.Ioo_subset_Icc_self : Set.Ioo a b ⊆ Set.Icc a b)) := by
  classical
  set i :=
    Set.inclusion (Set.Ioo_subset_Icc_self : Set.Ioo a b ⊆ Set.Icc a b)
  have hi_comp :
      Topology.IsInducing
        ((fun x : Set.Icc a b => (x : α)) ∘ i) := by
    simpa [i, Set.val_comp_inclusion] using
      (Topology.IsInducing.subtypeVal :
          Topology.IsInducing (Subtype.val : Set.Ioo a b → α))
  have hi_ind :
      Topology.IsInducing i :=
    (Topology.IsInducing.of_comp_iff
        (f := i)
        (g := fun x : Set.Icc a b => (x : α))
        (Topology.IsInducing.subtypeVal :
            Topology.IsInducing (Subtype.val : Set.Icc a b → α))).1 hi_comp
  have hclosureIoo : closure (Set.Ioo a b) = Set.Icc a b :=
    closure_Ioo h.ne
  have hclosure :
      Set.Icc a b ⊆ closure (Set.Ioo a b) := by
    intro x hx
    simpa [hclosureIoo] using hx
  have hdense :
      DenseRange i :=
    (denseRange_inclusion_iff
        (Set.Ioo_subset_Icc_self : Set.Ioo a b ⊆ Set.Icc a b)).2 hclosure
  exact ⟨hi_ind, hdense⟩


/-- If an interval `I` contains a point strictly to the left of `c`, then `c`
is a closure point of `I ∩ (-∞, c)`. -/
lemma Set.OrdConnected.mem_closure_inter_Iio {I : Set ℝ} (hI : I.OrdConnected)
    {c : I} (hleft : ∃ x ∈ I, x < c) :
    (c : ℝ) ∈ closure (I ∩ Set.Iio (c : ℝ)) := by
  rcases hleft with ⟨x0, hx0I, hx0c⟩
  have hsubset : Set.Ioo x0 (c : ℝ) ⊆ I ∩ Set.Iio (c : ℝ) := by
    intro x hx
    have hxI : x ∈ I := by
      have hseg := hI.out hx0I c.property
      exact hseg ⟨hx.1.le, hx.2.le⟩
    exact ⟨hxI, hx.2⟩
  have hc_mem : (c : ℝ) ∈ closure (Set.Ioo x0 (c : ℝ)) := by
    have hclosure : closure (Set.Ioo (x0 : ℝ) c) = Set.Icc (x0 : ℝ) c := by
      simpa using closure_Ioo (ne_of_lt hx0c)
    have hcIcc : (c : ℝ) ∈ Set.Icc (x0 : ℝ) c := by
      simp [hx0c.le]
    simpa [hclosure] using hcIcc
  exact closure_mono hsubset hc_mem


/-- If an interval `I` contains a point strictly to the right of `c`, then `c`
is a closure point of `I ∩ (c, ∞)`. -/
lemma Set.OrdConnected.mem_closure_inter_Ioi {I : Set ℝ} (hI : I.OrdConnected)
    {c : I} (hright : ∃ x ∈ I, c < x) :
    (c : ℝ) ∈ closure (I ∩ Set.Ioi (c : ℝ)) := by
  rcases hright with ⟨x0, hx0I, hcx0⟩
  have hsubset : Set.Ioo (c : ℝ) x0 ⊆ I ∩ Set.Ioi (c : ℝ) := by
    intro x hx
    have hxI : x ∈ I := by
      have hseg := hI.out c.property hx0I
      exact hseg ⟨hx.1.le, hx.2.le⟩
    exact ⟨hxI, hx.1⟩
  have hc_mem : (c : ℝ) ∈ closure (Set.Ioo (c : ℝ) x0) := by
    have hclosure : closure (Set.Ioo (c : ℝ) x0) = Set.Icc (c : ℝ) x0 := by
      simpa using closure_Ioo (ne_of_lt hcx0)
    have hcIcc : (c : ℝ) ∈ Set.Icc (c : ℝ) x0 := by
      simp [hcx0.le]
    simpa [hclosure] using hcIcc
  exact closure_mono hsubset hc_mem


/-- Every point of an open real interval has a symmetric subinterval contained in it. -/
lemma exists_Ioo_subset_of_mem {a b x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b) :
    ∃ δ > 0, Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ Set.Ioo a b := by
  classical
  obtain ⟨hx₀_left, hx₀_right⟩ := hx₀
  set δ := min (x₀ - a) (b - x₀)
  have hδ_pos : 0 < δ := by
    have hleft : 0 < x₀ - a := sub_pos.mpr hx₀_left
    have hright : 0 < b - x₀ := sub_pos.mpr hx₀_right
    simpa [δ] using lt_min hleft hright
  refine ⟨δ, hδ_pos, ?_⟩
  intro y hy
  have hy_left : x₀ - δ < y := hy.1
  have hy_right : y < x₀ + δ := hy.2
  have hδ_le_left : δ ≤ x₀ - a := min_le_left _ _
  have hδ_le_right : δ ≤ b - x₀ := min_le_right _ _
  have hxδ_left : a ≤ x₀ - δ := by
    have h' : δ + a ≤ x₀ := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        add_le_add_right hδ_le_left a
    have h'' : a + δ ≤ x₀ := by simpa [add_comm] using h'
    exact (le_sub_iff_add_le).2 h''
  have hxδ_right : x₀ + δ ≤ b := by
    have h' : x₀ + δ ≤ x₀ + (b - x₀) := by
      simpa [add_comm, add_left_comm] using add_le_add_right hδ_le_right x₀
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h'
  have hya : a < y := lt_of_le_of_lt hxδ_left hy_left
  have hyb : y < b := lt_of_lt_of_le hy_right hxδ_right
  exact ⟨hya, hyb⟩

/-- The extended-real open ray above a real endpoint is the coercion image of
    the corresponding real open ray together with the top element. -/
theorem EReal.Ioi_coe_eq_image_Ioi_union_top (ξ : ℝ) :
    Set.Ioi (ξ : EReal) = Real.toEReal '' Set.Ioi ξ ∪ ({(⊤ : EReal)} : Set EReal) := by
  rw [image_coe_Ioi]
  ext x
  simp [lt_top_iff_ne_top]

/-- For two real functions continuous on [0, 1], a pointwise inequality on (0, 1]
also holds at the left endpoint. -/
lemma leftEndpoint_le_of_forall_mem_Ioc_of_continuousOn
    {L R : ℝ → ℝ}
    (hL : ContinuousOn L (Set.Icc (0 : ℝ) 1))
    (hR : ContinuousOn R (Set.Icc (0 : ℝ) 1))
    (hle : ∀ α ∈ Set.Ioc (0 : ℝ) 1, L α ≤ R α) :
    L 0 ≤ R 0 := by
  -- The order relation is closed, so continuity lets the interior inequality pass to `α = 0`.
  have hzero : (0 : ℝ) ∈ closure (Set.Ioc (0 : ℝ) 1) := by
    rw [closure_Ioc (show (0 : ℝ) ≠ 1 by norm_num)]
    simp
  exact
    ContinuousWithinAt.closure_le hzero
      ((hL 0 (by simp)).mono Set.Ioc_subset_Icc_self)
      ((hR 0 (by simp)).mono Set.Ioc_subset_Icc_self)
      hle

namespace Set

/-- The rational times of a real interval together with its greatest time, if it exists. -/
private def rationalOrTopIndices (I : Set ℝ) : Set I :=
  {t | ∃ q : ℚ, (t : ℝ) = q} ∪ {t | IsTop t}

variable {I : Set ℝ}

/-- The rational times of a real interval together with its greatest time form a countable set. -/
private lemma countableRationalOrTopIndices :
    (rationalOrTopIndices I).Countable := by
  -- Rational times are the pullback of the countable set `Set.range Rat.cast`.
  have hRat :
      ({t : I | ∃ q : ℚ, (t : ℝ) = q} : Set I).Countable := by
    have hRange : (Set.range (Rat.cast : ℚ → ℝ)).Countable := Set.countable_range _
    -- Pull the countable ambient rational set back along the subtype coercion.
    have hPre : ((fun t : I ↦ (t : ℝ)) ⁻¹' Set.range (Rat.cast : ℚ → ℝ)).Countable := by
      refine hRange.preimage ?_
      intro a b hab
      exact Subtype.ext hab
    -- Normalize the pullback set to the existential description used in `rationalOrTopIndices`.
    convert hPre using 1
    ext t
    simp [Set.mem_range, eq_comm]
  -- A top element is unique when it exists, so the top part is countable as well.
  have hTop : ({t : I | IsTop t} : Set I).Countable := Set.countable_isTop I
  simpa [rationalOrTopIndices] using hRat.union hTop

/-- A greatest time of the interval belongs to the set of rational or greatest times. -/
private lemma memRationalOrTopIndices_of_isTop {t : I} (ht : IsTop t) :
    t ∈ rationalOrTopIndices I := by
  exact Or.inr ht

/-- Every time of a real interval lies in the closure of the rational or greatest times
at or above it. -/
private lemma memClosure_rationalOrTopIndices_Ici
    (hI : I.OrdConnected) (t : I) :
    t ∈ closure (Set.Ici t ∩ rationalOrTopIndices I) := by
  classical
  by_cases ht : IsTop t
  · -- A maximal endpoint already belongs to the distinguished index set.
    exact subset_closure ⟨Set.mem_Ici.2 le_rfl, memRationalOrTopIndices_of_isTop ht⟩
  · -- Otherwise the upper slice is nontrivial, and rational points are dense in it.
    have hz : ∃ z : I, ¬ z ≤ t := by
      by_contra hNo
      apply ht
      intro z
      by_contra hzt
      exact hNo ⟨z, hzt⟩
    rcases hz with ⟨z, hz⟩
    have htz : t < z := lt_of_not_ge hz
    let s : Set ℝ := (I : Set ℝ) ∩ Set.Ici (t : ℝ)
    have hsConn : s.OrdConnected := hI.inter Set.ordConnected_Ici
    have hsNontrivial : s.Nontrivial := by
      refine ⟨(t : ℝ), ⟨t.2, Set.mem_Ici.2 le_rfl⟩, (z : ℝ), ⟨z.2, htz.le⟩, ne_of_lt htz⟩
    have htClosureRat : (t : ℝ) ∈ closure (s ∩ Set.range (Rat.cast : ℚ → ℝ)) := by
      rw [closure_ordConnected_inter_rat hsConn hsNontrivial]
      exact subset_closure ⟨t.2, Set.mem_Ici.2 le_rfl⟩
    have hsubset :
        s ∩ Set.range (Rat.cast : ℚ → ℝ) ⊆
          ((↑) : I → ℝ) '' (Set.Ici t ∩ rationalOrTopIndices I) := by
      intro x hx
      rcases hx with ⟨⟨hxI, hxt⟩, hxRat⟩
      rcases hxRat with ⟨q, rfl⟩
      refine ⟨⟨(q : ℝ), hxI⟩, ⟨hxt, Or.inl ⟨q, rfl⟩⟩, rfl⟩
    have htClosure :
        (t : ℝ) ∈ closure (((↑) : I → ℝ) '' (Set.Ici t ∩ rationalOrTopIndices I)) :=
      closure_mono hsubset htClosureRat
    simpa using
      (closure_subtype (x := t) (s := Set.Ici t ∩ rationalOrTopIndices I)).2 htClosure

/-- An order-connected subset of the reals admits a countable set of times such that each
time lies in the closure of the chosen times at or above it, in the subtype topology. -/
theorem OrdConnected.exists_countable_right_dense (hI : I.OrdConnected) :
    ∃ S : Set I, S.Countable ∧ ∀ t : I, t ∈ closure (Set.Ici t ∩ S) :=
  ⟨rationalOrTopIndices I, countableRationalOrTopIndices, memClosure_rationalOrTopIndices_Ici hI⟩

end Set

/-- If `a + (1 - t) * c ≤ b` for all `t ∈ (0,1)`, then `a + c ≤ b`. -/
lemma le_of_forall_one_sub_mul_le {a b c : ℝ}
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, a + (1 - t) * c ≤ b) :
    a + c ≤ b := by
  have hzero : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (show (0 : ℝ) ≠ 1 by norm_num)]
    simp
  have hL : Continuous (fun t : ℝ => a + (1 - t) * c) :=
    continuous_const.add ((continuous_const.sub continuous_id).mul continuous_const)
  simpa only [sub_zero, one_mul] using
    ContinuousWithinAt.closure_le hzero hL.continuousWithinAt
      (continuous_const (y := b)).continuousWithinAt h

open scoped Topology in
/-- Two pairs of functions on a real open interval agree at each endpoint of their
pointwise bands if the bands are nested and the opposite one-sided limits exchange
the left and right endpoints within each pair. -/
theorem Set.eq_on_Ioo_of_crossLimits {α : Type*} [PartialOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] {a b : ℝ} (l₁ r₁ l₂ r₂ : ℝ → α)
    (hr₁ : ∀ x ∈ Set.Ioo a b, Filter.Tendsto r₁ (𝓝[<] x) (𝓝 (l₁ x)))
    (hr₂ : ∀ x ∈ Set.Ioo a b, Filter.Tendsto r₂ (𝓝[<] x) (𝓝 (l₂ x)))
    (hl₁ : ∀ x ∈ Set.Ioo a b, Filter.Tendsto l₁ (𝓝[>] x) (𝓝 (r₁ x)))
    (hl₂ : ∀ x ∈ Set.Ioo a b, Filter.Tendsto l₂ (𝓝[>] x) (𝓝 (r₂ x)))
    (hband : ∀ x ∈ Set.Ioo a b, l₂ x ≤ l₁ x ∧ r₁ x ≤ r₂ x) :
    ∀ ⦃x⦄, x ∈ Set.Ioo a b → l₂ x = l₁ x ∧ r₁ x = r₂ x := by
  intro x hx
  have hneLeft : (𝓝[<] x).NeBot :=
    nhdsLT_neBot_of_exists_lt ⟨x - 1, by simp⟩
  have hneRight : (𝓝[>] x).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hLeft : l₁ x ≤ l₂ x := by
    apply le_of_tendsto_of_tendsto (hr₁ x hx) (hr₂ x hx)
    rw [← nhdsWithin_Ioo_eq_nhdsLT hx.1]
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hband z ⟨hz.1, hz.2.trans hx.2⟩).2
  have hRight : r₂ x ≤ r₁ x := by
    apply le_of_tendsto_of_tendsto (hl₂ x hx) (hl₁ x hx)
    rw [← nhdsWithin_Ioo_eq_nhdsGT hx.2]
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hband z ⟨hx.1.trans hz.1, hz.2⟩).1
  exact ⟨(hband x hx).1.antisymm hLeft, (hband x hx).2.antisymm hRight⟩

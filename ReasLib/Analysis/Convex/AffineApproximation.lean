/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Data.List.TFAE
public import ReasLib.Analysis.Convex.AffineMinorant
public import ReasLib.Topology.Order.PartialMax
public import ReasLib.Analysis.Convex.Deriv
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Approximation by supporting affine minorants

For a real-valued function on an open convex subset of a finite-dimensional real normed
space, convexity is equivalent to admitting a touching affine minorant at every point.
It is also equivalent to being the pointwise supremum of a nonempty family of all its
affine minorants, or the pointwise limit of successive finite maxima of a sequence
of affine minorants.
-/

public section

open Filter Function Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section

variable {G : Set E} {φ : E → ℝ}

/-- The strict epigraph of a convex function on an open convex domain is
open in the ambient product space. -/
private lemma strict_epigraph_isOpen [FiniteDimensional ℝ E]
    (hG_open : IsOpen G) (hφ : ConvexOn ℝ G φ) :
    IsOpen {p : E × ℝ | p.1 ∈ G ∧ φ p.1 < p.2} := by
  have hcont : ContinuousOn (fun p : E × ℝ ↦ φ p.1 - p.2)
      (G ×ˢ (Set.univ : Set ℝ)) := by
    -- Continuity on `G × ℝ` comes from continuity of `φ` on the open set `G`.
    have hφc : ContinuousOn φ G := hφ.continuousOn hG_open
    exact (hφc.comp continuous_fst.continuousOn fun _ hp ↦ hp.1).sub continuous_snd.continuousOn
  refine isOpen_iff_mem_nhds.2 ?_
  intro p hp
  have hpG : p ∈ G ×ˢ (Set.univ : Set ℝ) := by
    simpa using hp.1
  have hmem : {q : E × ℝ | φ q.1 - q.2 < 0} ∈
      𝓝[ G ×ˢ (Set.univ : Set ℝ)] p := by
    -- The inequality `φ p.1 < p.2` is exactly `F p < 0`, so continuity gives a neighborhood
    -- where the same strict inequality persists.
    have : φ p.1 - p.2 ∈ Set.Iio 0 := by
      exact sub_neg.mpr hp.2
    exact (hcont p hpG).preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds this)
  rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hmem with ⟨u, hu, huF⟩
  have hu' : u ∩ (G ×ˢ (Set.univ : Set ℝ)) ∈ 𝓝 p := by
    exact inter_mem hu ((hG_open.prod isOpen_univ).mem_nhds hpG)
  exact mem_of_superset hu' fun q hq ↦
    ⟨hq.2.1, sub_neg.mp (huF hq)⟩

/-- A strict separator of the graph point from the strict epigraph
normalizes to a touching supporting affine minorant on `G`. -/
private lemma supporting_affine_map_of_strict_epigraph_separator
    (x₀ : G)
    (L : StrongDual ℝ (E × ℝ))
    (hsep : ∀ p : E × ℝ,
      p.1 ∈ G ∧ φ p.1 < p.2 → L ((x₀ : E), φ x₀) < L p) :
    ∃ g ∈ affineMinorantsOn G φ, g x₀ = φ x₀ := by
  let u : E →L[ℝ] ℝ :=
    L.comp (ContinuousLinearMap.inl ℝ (E) ℝ)
  let α : ℝ := L (0, 1)
  have hdecomp (z : E) (t : ℝ) :
      L (z, t) = u z + t * α := by
    rw [show (z, t) = (z, 0) + (0, t) by simp, map_add]
    rw [show L (0, t) = t * α by
      rw [show ((0 : E), t) =
          t • ((0 : E), (1 : ℝ)) by simp, map_smul]
      simp [α, smul_eq_mul]]
    simp [u]
  have hα_pos : 0 < α := by
    -- Testing the separator on the vertical ray above `((x₀ : E), φ x₀)` forces the `ℝ`-part of
    -- the functional to be strictly positive.
    have h := hsep ((x₀ : E), φ x₀ + 1) ⟨x₀.2, by linarith⟩
    rw [hdecomp, hdecomp] at h
    linarith
  have hle : ∀ y : G, -α⁻¹ * u y + (φ x₀ + α⁻¹ * u x₀) ≤ φ y := by
    intro y
    by_contra hy
    have hforall : ∀ ε > 0, -α⁻¹ * u y + (φ x₀ + α⁻¹ * u x₀) < φ y + ε := by
      intro ε hε
      -- Evaluating the separator on points just above `(y, φ y)` yields the desired affine
      -- inequality after dividing by the positive coefficient `α`.
      have h := hsep (y, φ y + ε) ⟨y.2, by linarith⟩
      rw [hdecomp, hdecomp] at h
      have hdiv : (u x₀ - u y) / α < φ y + ε - φ x₀ := by
        apply (div_lt_iff₀ hα_pos).2
        linarith
      rw [div_eq_mul_inv] at hdiv
      linarith only [hdiv, show (u x₀ - u y) * α⁻¹ = α⁻¹ * u x₀ - α⁻¹ * u y by ring]
    have hε : 0 < (-α⁻¹ * u y + (φ x₀ + α⁻¹ * u x₀) - φ y) / 2 := by
      linarith
    have := hforall _ hε
    linarith
  let l : E →ₗ[ℝ] ℝ := ((-α⁻¹) • u : _ →L[ℝ] ℝ)
  refine ⟨domRestrict G l + const G (φ x₀ + α⁻¹ * u x₀), ?_, ?_⟩
  · -- The normalized affine map stays below `φ` on `G`.
    refine mem_affineMinorantsOn.2 ?_
    refine ⟨?_, l, φ x₀ + α⁻¹ * u x₀, rfl⟩
    intro y
    change l y + (φ x₀ + α⁻¹ * u x₀) ≤ φ y
    simpa [l, smul_eq_mul] using hle y
  · -- The affine map was normalized to touch `φ` at `x₀`.
    change l x₀ + (φ x₀ + α⁻¹ * u x₀) = φ x₀
    simp [l, smul_eq_mul]

end

variable [FiniteDimensional ℝ E]

/-- A convex real-valued function on an open subset of a finite-dimensional real normed
space has a touching affine minorant at every point of the domain. -/
lemma ConvexOn.exists_affineMinorant_touch {I : Set E} (hI_open : IsOpen I)
    {φ : E → ℝ} (hφ : ConvexOn ℝ I φ) :
    ∀ x₀ : I, ∃ g ∈ affineMinorantsOn I φ, g x₀ = φ x₀ := by
  intro x₀
  let A : Set (E × ℝ) := {p | p.1 ∈ I ∧ φ p.1 < p.2}
  have hA_convex : Convex ℝ A := by
    simpa [A] using hφ.convex_strict_epigraph
  have hA_open : IsOpen A := by
    simpa [A] using strict_epigraph_isOpen hI_open hφ
  have hx₀_not_mem : ((x₀ : E), φ x₀) ∉ A := by
    simp [A]
  obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open hA_convex hA_open hx₀_not_mem
  exact supporting_affine_map_of_strict_epigraph_separator x₀ L
    (fun p hp ↦ hL p (by simpa [A] using hp))

/-- For a real-valued function on an open convex subset of a finite-dimensional real normed
space, convexity, contact by an affine minorant at every point, recovery as the supremum of the nonempty
family of affine minorants, and pointwise convergence of partial maxima of a
sequence of affine minorants are equivalent. -/
theorem ConvexOn.tfae_supportingAffineMinorants {I : Set E} (hI_open : IsOpen I)
    (hI_convex : Convex ℝ I) (φ : E → ℝ) :
    List.TFAE
      [ConvexOn ℝ I φ,
        ∀ x₀ : I, ∃ g ∈ affineMinorantsOn I φ, g x₀ = φ x₀,
        (affineMinorantsOn I φ).Nonempty ∧
          sSup (affineMinorantsOn I φ) = domRestrict I φ,
        ∃ g : ℕ → I → ℝ,
          (∀ n, g n ∈ affineMinorantsOn I φ) ∧
            ∀ x : I, Filter.Tendsto (fun n ↦ partialMax g n x) Filter.atTop (𝓝 (φ x))] := by
  classical
  tfae_have 1 → 2 := by
    intro hφ
    exact ConvexOn.exists_affineMinorant_touch hI_open hφ
  tfae_have 2 → 3 := by
    intro hcontact
    exact affineMinorantsOn_nonempty_and_sSup_eq_of_forall_contact hcontact
  tfae_have 3 → 4 := by
    intro hsup
    have hIsLUB : IsLUB (affineMinorantsOn I φ) (domRestrict I φ) := by
      rw [← hsup.2]
      refine isLUB_csSup hsup.1 ?_
      exact ⟨domRestrict I φ, fun g hg y ↦ (mem_affineMinorantsOn.mp hg).1 y⟩
    obtain ⟨g, hg, hgSup⟩ := exists_seq_affineMinorantsOn_of_isLUB hsup.1 hIsLUB
    refine ⟨g, hg, ?_⟩
    intro x
    have hbddg : BddAbove (Set.range (fun n ↦ g n x)) := by
      refine ⟨φ x, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (mem_affineMinorantsOn.mp (hg n)).1 x
    have hlim := tendsto_partialMax_atTop_ciSup g x hbddg
    have hxSup : (⨆ n, g n x) = φ x := by
      simpa [domRestrict] using congrFun hgSup x
    simpa [hxSup] using hlim
  tfae_have 4 → 3 := by
    intro hseq
    rcases hseq with ⟨g, hg, hconv⟩
    refine ⟨⟨g 0, hg 0⟩, ?_⟩
    ext x
    apply le_antisymm
    · rw [sSup_apply_eq_sSup_image]
      exact csSup_le (image_nonempty.mpr ⟨g 0, hg 0⟩) fun z hz ↦ by
        rcases hz with ⟨f, hf, rfl⟩
        exact (mem_affineMinorantsOn.mp hf).1 x
    · have hEvalBdd : BddAbove (Function.eval x '' affineMinorantsOn I φ) := by
        refine ⟨φ x, ?_⟩
        rintro _ ⟨f, hf, rfl⟩
        exact (mem_affineMinorantsOn.mp hf).1 x
      have hle_support : ∀ n, g n x ≤ sSup (affineMinorantsOn I φ) x := by
        intro n
        rw [sSup_apply_eq_sSup_image]
        exact le_csSup hEvalBdd ⟨g n, hg n, rfl⟩
      have hpartial_le : ∀ n, partialMax g n x ≤ sSup (affineMinorantsOn I φ) x := by
        intro n
        induction n with
        | zero =>
            simpa [partialMax_zero] using hle_support 0
        | succ n ihn =>
            rw [partialMax_succ]
            exact max_le ihn (hle_support (n + 1))
      have hsSup_tendsto :
          Filter.Tendsto (fun _ : ℕ ↦ sSup (affineMinorantsOn I φ) x) Filter.atTop
            (𝓝 (sSup (affineMinorantsOn I φ) x)) :=
        tendsto_const_nhds
      have hle := le_of_tendsto_of_tendsto' (hconv x) hsSup_tendsto hpartial_le
      simpa [domRestrict] using hle
  tfae_have 3 → 1 := by
    intro hsup
    rw [ConvexOn]
    refine ⟨hI_convex, ?_⟩
    intro x hx y hy a b ha hb hab
    have hz_mem : a • x + b • y ∈ I := hI_convex hx hy ha hb hab
    let z : I := ⟨a • x + b • y, hz_mem⟩
    have hz_eq : sSup (affineMinorantsOn I φ) z = φ (a • x + b • y) := by
      simpa [z, domRestrict] using congrFun hsup.2 z
    have hsSup_le : sSup (affineMinorantsOn I φ) z ≤ a * φ x + b * φ y := by
      rw [sSup_apply_eq_sSup_image]
      refine csSup_le (image_nonempty.mpr hsup.1) ?_
      rintro _ ⟨g, hg, rfl⟩
      rcases mem_affineMinorantsOn.mp hg with ⟨hminor, l, c, rfl⟩
      have hx_le : l x + c ≤ φ x := by
        simpa [domRestrict] using hminor ⟨x, hx⟩
      have hy_le : l y + c ≤ φ y := by
        simpa [domRestrict] using hminor ⟨y, hy⟩
      have h_aff : l (a • x + b • y) + c = a * (l x + c) + b * (l y + c) := by
        have hl : l (a • x + b • y) = a * l x + b * l y := by
          calc
            l (a • x + b • y) = l (a • x) + l (b • y) := by rw [map_add]
            _ = a • l x + b • l y := by rw [map_smul, map_smul]
            _ = a * l x + b * l y := by simp [smul_eq_mul]
        have hc : c = a * c + b * c := by
          have hmul := congrArg (fun r : ℝ ↦ c * r) hab
          simpa [mul_add, mul_comm, mul_left_comm, mul_assoc] using hmul.symm
        have hsum : a * (l x + c) + b * (l y + c) = a * l x + b * l y + c := by
          calc
            a * (l x + c) + b * (l y + c) = a * l x + b * l y + (a * c + b * c) := by ring
            _ = a * l x + b * l y + c := by rw [← hc]
        calc
          l (a • x + b • y) + c = a * l x + b * l y + c := by rw [hl]
          _ = a * (l x + c) + b * (l y + c) := hsum.symm
      have hineq : l (a • x + b • y) + c ≤ a * φ x + b * φ y := by
        rw [h_aff]
        exact add_le_add (mul_le_mul_of_nonneg_left hx_le ha)
          (mul_le_mul_of_nonneg_left hy_le hb)
      simpa [z, domRestrict] using hineq
    exact hz_eq.symm ▸ hsSup_le
  tfae_finish

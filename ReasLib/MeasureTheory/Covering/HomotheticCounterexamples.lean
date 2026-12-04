/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import ReasLib.MeasureTheory.Covering.Homothetic
import ReasLib.MeasureTheory.Measure.Simplex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Counterexamples to large disjoint selections

A family of sheared strips in the plane has finite union area while every finite
pairwise disjoint subfamily contains at most one strip. Two of the strips fail to be
positive homothetic copies. A second construction uses translates of one asymmetric
open simplex in dimension five. In both constructions an explicit lower bound on the
union volume shows that the large-measure selection bound fails.
-/

public section

open scoped BigOperators Pointwise Topology
open MeasureTheory Set

namespace MeasureTheory.Homothetic

/-- The sheared strip used in the counterexample family. -/
private def shearStrip (t : ℝ) : Set (Fin 2 → ℝ) :=
  {p | |p 0| < 1 ∧ |p 1 - t * p 0| < (1 / 10 : ℝ)}

/-- The explicit family of sheared strips indexed by slopes in
`[0, 10]`. -/
private def shearStripFamily : Set (Set (Fin 2 → ℝ)) :=
  Set.range fun t : Set.Icc (0 : ℝ) 10 ↦ shearStrip t.1

/-- A large triangle contained in the union of the strip family. -/
private def shearStripLowerTriangle : Set (Fin 2 → ℝ) :=
  {p | p 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ p 1 ∈ Set.Ioo (0 : ℝ) (10 * p 0)}

/-- A fixed bounding rectangle for the strip union. -/
private def shearStripBoundingRectangle : Set (Fin 2 → ℝ) :=
  {p | |p 0| < 1 ∧ |p 1| < (11 : ℝ)}

/-- Coordinate bounds imply boundedness in `Fin 2 → ℝ`. -/
private lemma bounded_of_coordinate_bounds {s : Set (Fin 2 → ℝ)} {R : ℝ}
    (hR : 0 ≤ R) (hs : ∀ p ∈ s, ‖p 0‖ ≤ R ∧ ‖p 1‖ ≤ R) :
    Bornology.IsBounded s := by
  -- the sup norm on `Fin 2 → ℝ` is controlled by the two coordinate bounds, so the
  -- whole set lies in a fixed closed ball.
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨R, ?_⟩
  intro p hp
  have hp0 : ‖p 0‖ ≤ R := (hs p hp).1
  have hp1 : ‖p 1‖ ≤ R := (hs p hp).2
  have hp0' : ‖p 0‖₊ ≤ ⟨R, hR⟩ := by
    exact_mod_cast hp0
  have hp1' : ‖p 1‖₊ ≤ ⟨R, hR⟩ := by
    exact_mod_cast hp1
  have hsup : Finset.univ.sup (fun i : Fin 2 ↦ ‖p i‖₊) ≤ ⟨R, hR⟩ := by
    apply Finset.sup_le
    intro i hi
    fin_cases i
    · simpa using hp0'
    · simpa using hp1'
  have hnorm : ‖p‖ ≤ R := by
    rw [Pi.norm_def]
    exact_mod_cast hsup
  simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm

/-- Normalize `piFinTwo` image membership to the canonical
two-coordinate point `![q.1, q.2]`. -/
private lemma mem_image_piFinTwo_iff {s : Set (Fin 2 → ℝ)} {q : ℝ × ℝ} :
    q ∈ (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)) '' s ↔ ![q.1, q.2] ∈ s := by
  constructor
  · intro hq
    rcases hq with ⟨p, hp, hpq⟩
    -- identify the preimage point coordinatewise so the image witness becomes the
    -- canonical vector `![q.1, q.2]`.
    have hp_eq : p = ![q.1, q.2] := by
      ext i
      fin_cases i
      · exact congrArg Prod.fst hpq
      · exact congrArg Prod.snd hpq
    simpa [hp_eq] using hp
  · intro hq
    -- the canonical vector maps back to `q` by the defining formula of
    -- `MeasurableEquiv.piFinTwo`.
    refine ⟨![q.1, q.2], hq, rfl⟩

/-- The strip image in product coordinates is a standard
`regionBetween` set. -/
private lemma image_shearStrip_eq_regionBetween (t : ℝ) :
    (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)) '' shearStrip t =
      regionBetween (fun x : ℝ ↦ t * x - (1 / 10 : ℝ))
        (fun x : ℝ ↦ t * x + (1 / 10 : ℝ)) (Set.Ioo (-1 : ℝ) 1) := by
  -- after the `piFinTwo` image is normalized to `![q.1, q.2]`, the strip
  -- inequalities and the `regionBetween` inequalities are the same affine bounds.
  ext q
  rw [mem_image_piFinTwo_iff]
  constructor
  · rintro ⟨hq0, hq1⟩
    refine ⟨?_, ?_⟩
    · simpa [abs_lt] using hq0
    · rw [abs_lt] at hq1
      have hlow : -(1 / 10 : ℝ) < q.2 - t * q.1 := by
        simpa using hq1.1
      have hhigh : q.2 - t * q.1 < (1 / 10 : ℝ) := by
        simpa using hq1.2
      rw [Set.mem_Ioo]
      constructor <;> linarith
  · rintro ⟨hq0, hq1⟩
    refine ⟨?_, ?_⟩
    · simpa [abs_lt] using hq0
    · rw [Set.mem_Ioo] at hq1
      rw [abs_lt]
      constructor
      · have : -(1 / 10 : ℝ) < q.2 - t * q.1 := by linarith [hq1.1]
        simpa using this
      · have : q.2 - t * q.1 < (1 / 10 : ℝ) := by linarith [hq1.2]
        simpa using this

/-- `piFinTwo` preserves real-valued volume on measurable sets. -/
private lemma volumeReal_piFinTwo_image_eq {s : Set (Fin 2 → ℝ)} (hs : MeasurableSet s) :
    volume.real ((MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)) '' s) = volume.real s := by
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)
  have hmap : (volume.map e) = (volume : Measure (ℝ × ℝ)) :=
    (MeasureTheory.volume_preserving_piFinTwo (fun _ ↦ ℝ)).map_eq
  -- package the measure-preserving equivalence at the `volume.real` level so the
  -- downstream strip-area computations never reopen the `map` transport.
  calc
    volume.real (e '' s) = (volume.map e).real (e '' s) := by simp [hmap]
    _ = volume.real (e ⁻¹' (e '' s)) := by
      rw [MeasureTheory.map_measureReal_apply e.measurable (e.measurableSet_image.2 hs)]
    _ = volume.real s := by simp

/-- Rewrite `regionBetween` volume directly as a real-valued
integral. -/
private lemma volumeReal_regionBetween_eq_integral {f g : ℝ → ℝ} {s : Set ℝ}
    (hf_int : IntegrableOn f s) (hg_int : IntegrableOn g s) (hs : MeasurableSet s)
    (hfg : ∀ x ∈ s, f x ≤ g x) :
    volume.real (regionBetween f g s) = ∫ x in s, (g x - f x) := by
  have hnonneg : 0 ≤ ∫ x in s, (g x - f x) := by
    -- the pointwise order on `s` turns the strip-height integral into a
    -- nonnegative real number, so `ENNReal.toReal_ofReal` applies without further transport.
    exact setIntegral_nonneg hs fun x hx ↦ sub_nonneg.mpr (hfg x hx)
  -- after rewriting ambient product volume once, the existing `regionBetween`
  -- theorem gives the desired real-valued formula directly.
  rw [measureReal_def, MeasureTheory.Measure.volume_eq_prod,
    volume_regionBetween_eq_integral hf_int hg_int hs hfg]
  simpa using ENNReal.toReal_ofReal hnonneg

/-- Every strip has the same real volume `2 / 5`. -/
private lemma volumeReal_shearStrip (t : ℝ) :
    volume.real (shearStrip t) = (2 / 5 : ℝ) := by
  have hf_cont : Continuous fun x : ℝ ↦ t * x - (1 / 10 : ℝ) := by continuity
  have hg_cont : Continuous fun x : ℝ ↦ t * x + (1 / 10 : ℝ) := by continuity
  have hstrip_meas : MeasurableSet (shearStrip t) := by
    -- measurability is inherited from the product-coordinate `regionBetween`
    -- description, so the volume-preserving bridge can be applied once and for all.
    refine (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)).measurableSet_image.1 ?_
    rw [image_shearStrip_eq_regionBetween]
    exact measurableSet_regionBetween hf_cont.measurable hg_cont.measurable measurableSet_Ioo
  have hf_int : IntegrableOn (fun x : ℝ ↦ t * x - (1 / 10 : ℝ)) (Set.Ioo (-1 : ℝ) 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
    exact hf_cont.intervalIntegrable (-1) 1
  have hg_int : IntegrableOn (fun x : ℝ ↦ t * x + (1 / 10 : ℝ)) (Set.Ioo (-1 : ℝ) 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
    exact hg_cont.intervalIntegrable (-1) 1
  calc
    volume.real (shearStrip t)
        = volume.real ((MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)) '' shearStrip t) := by
            symm
            exact volumeReal_piFinTwo_image_eq hstrip_meas
    _ = volume.real
          (regionBetween (fun x : ℝ ↦ t * x - (1 / 10 : ℝ))
            (fun x : ℝ ↦ t * x + (1 / 10 : ℝ)) (Set.Ioo (-1 : ℝ) 1)) := by
          rw [image_shearStrip_eq_regionBetween]
    _ = ∫ x in Set.Ioo (-1 : ℝ) 1, ((t * x + (1 / 10 : ℝ)) - (t * x - (1 / 10 : ℝ))) := by
          apply volumeReal_regionBetween_eq_integral hf_int hg_int measurableSet_Ioo
          intro x hx
          linarith
    _ = ∫ _ in Set.Ioo (-1 : ℝ) 1, (1 / 5 : ℝ) := by
          congr with x
          ring
    _ = volume.real (Set.Ioo (-1 : ℝ) 1) * (1 / 5 : ℝ) := by
          rw [setIntegral_const, smul_eq_mul]
    _ = (2 / 5 : ℝ) := by
          norm_num [measureReal_def, Real.volume_Ioo]

/-- The lower triangle image is the expected `regionBetween` set. -/
private lemma image_shearStripLowerTriangle_eq_regionBetween :
    (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)) '' shearStripLowerTriangle =
      regionBetween (fun _ : ℝ ↦ (0 : ℝ)) (fun x : ℝ ↦ (10 : ℝ) * x) (Set.Ioo (0 : ℝ) 1) := by
  -- after the same `piFinTwo` normalization, the triangle inequalities already
  -- match the `regionBetween` normal form verbatim.
  ext q
  rw [mem_image_piFinTwo_iff]
  rfl

/-- The lower triangle has real volume `5`. -/
private lemma volumeReal_shearStripLowerTriangle :
    volume.real shearStripLowerTriangle = (5 : ℝ) := by
  have htriangle_meas : MeasurableSet shearStripLowerTriangle := by
    -- reuse the same image-measurability bridge so the triangle area proof stays in
    -- product coordinates after one rewrite.
    refine (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)).measurableSet_image.1 ?_
    rw [image_shearStripLowerTriangle_eq_regionBetween]
    exact measurableSet_regionBetween measurable_const
      ((by continuity : Continuous fun x : ℝ ↦ (10 : ℝ) * x).measurable) measurableSet_Ioo
  have hg_cont : Continuous fun x : ℝ ↦ (10 : ℝ) * x := by continuity
  have hf_int : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    exact continuous_const.intervalIntegrable 0 1
  have hg_int : IntegrableOn (fun x : ℝ ↦ (10 : ℝ) * x) (Set.Ioo (0 : ℝ) 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    exact hg_cont.intervalIntegrable 0 1
  calc
    volume.real shearStripLowerTriangle
        = volume.real ((MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)) '' shearStripLowerTriangle) := by
            symm
            exact volumeReal_piFinTwo_image_eq htriangle_meas
    _ = volume.real
          (regionBetween (fun _ : ℝ ↦ (0 : ℝ)) (fun x : ℝ ↦ (10 : ℝ) * x)
            (Set.Ioo (0 : ℝ) 1)) := by
          rw [image_shearStripLowerTriangle_eq_regionBetween]
    _ = ∫ x in Set.Ioo (0 : ℝ) 1, ((10 : ℝ) * x - 0) := by
          apply volumeReal_regionBetween_eq_integral hf_int hg_int measurableSet_Ioo
          intro x hx
          nlinarith [hx.1.le]
    _ = ∫ x in Set.Ioo (0 : ℝ) 1, (10 : ℝ) * x := by simp
    _ = ∫ x in (0 : ℝ)..1, (10 : ℝ) * x := by
          symm
          rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
            integral_Ioc_eq_integral_Ioo]
    _ = (5 : ℝ) := by
          rw [intervalIntegral.integral_const_mul, integral_id]
          norm_num

/-- Each strip is open, bounded, and convex. -/
private lemma isOpenBoundedConvexSet_shearStrip {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 10) :
    IsOpenBoundedConvexSet (shearStrip t) := by
  rcases ht with ⟨ht_nonneg, ht_le_ten⟩
  let proj0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  let shear : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) - t • proj0
  have hstrip_repr :
      shearStrip t =
        (fun p : Fin 2 → ℝ ↦ p 0) ⁻¹' Set.Ioo (-1 : ℝ) 1 ∩
          (fun p : Fin 2 → ℝ ↦ p 1 - t * p 0) ⁻¹' Set.Ioo (-(1 / 10 : ℝ)) (1 / 10 : ℝ) := by
    ext p
    simp [shearStrip, abs_lt]
  have hopen0 : IsOpen ((fun p : Fin 2 → ℝ ↦ p 0) ⁻¹' Set.Ioo (-1 : ℝ) 1) := by
    exact (show Continuous (fun p : Fin 2 → ℝ ↦ p 0) from continuous_apply 0).isOpen_preimage
      (Set.Ioo (-1 : ℝ) 1) isOpen_Ioo
  have hopen1 :
      IsOpen ((fun p : Fin 2 → ℝ ↦ p 1 - t * p 0) ⁻¹' Set.Ioo (-(1 / 10 : ℝ)) (1 / 10 : ℝ)) := by
    have hcont : Continuous fun p : Fin 2 → ℝ ↦ p 1 - t * p 0 := by continuity
    exact hcont.isOpen_preimage (Set.Ioo (-(1 / 10 : ℝ)) (1 / 10 : ℝ)) isOpen_Ioo
  have hconv0 : Convex ℝ ((fun p : Fin 2 → ℝ ↦ p 0) ⁻¹' Set.Ioo (-1 : ℝ) 1) := by
    simpa [proj0] using (convex_Ioo (-1 : ℝ) 1).linear_preimage proj0
  have hconv1 :
      Convex ℝ ((fun p : Fin 2 → ℝ ↦ p 1 - t * p 0) ⁻¹' Set.Ioo (-(1 / 10 : ℝ)) (1 / 10 : ℝ)) := by
    have hcoe : (shear : (Fin 2 → ℝ) → ℝ) = (fun p ↦ p 1 - t * p 0) := rfl
    rw [← hcoe]
    exact (convex_Ioo (-(1 / 10 : ℝ)) (1 / 10 : ℝ)).linear_preimage shear
  refine ⟨?_, ?_, ?_⟩
  · -- the strip is the intersection of two open slabs cut out by continuous
    -- coordinate functionals.
    rw [hstrip_repr]
    exact hopen0.inter hopen1
  · -- the slope bound `0 ≤ t ≤ 10` gives uniform coordinate bounds, hence
    -- boundedness in the sup norm on `Fin 2 → ℝ`.
    refine bounded_of_coordinate_bounds (show (0 : ℝ) ≤ 11 by norm_num) ?_
    intro p hp
    rcases hp with ⟨hp0, hp1⟩
    have hp0_le : |p 0| ≤ 11 := by nlinarith [hp0]
    have hmul : |t * p 0| ≤ 10 := by
      calc
        |t * p 0| = |t| * |p 0| := by rw [abs_mul]
        _ = t * |p 0| := by rw [abs_of_nonneg ht_nonneg]
        _ ≤ t := by nlinarith [hp0]
        _ ≤ 10 := by exact ht_le_ten
    have hsum : |p 1 - t * p 0| + |t * p 0| < 11 := by
      nlinarith
    have hdecomp : p 1 = (p 1 - t * p 0) + t * p 0 := by ring
    have hp1_abs : |p 1| ≤ |p 1 - t * p 0| + |t * p 0| := by
      have habs := abs_add_le (p 1 - t * p 0) (t * p 0)
      rw [← hdecomp] at habs
      exact habs
    have hp1_le : |p 1| ≤ 11 := by
      exact le_of_lt (lt_of_le_of_lt hp1_abs hsum)
    exact ⟨by simpa [Real.norm_eq_abs] using hp0_le, by simpa [Real.norm_eq_abs] using hp1_le⟩
  · -- convexity is inherited from the two interval preimages under linear maps.
    rw [hstrip_repr]
    exact hconv0.inter hconv1

/-- Every strip in the family contains the origin. -/
private lemma zero_mem_shearStripFamily_member {U : Set (Fin 2 → ℝ)} (hU : U ∈ shearStripFamily) :
    (0 : Fin 2 → ℝ) ∈ U := by
  -- the origin satisfies both strip inequalities for every slope.
  rcases hU with ⟨t, -, rfl⟩
  simp [shearStrip]

/-- The lower triangle lies inside the strip union. -/
private lemma shearStripLowerTriangle_subset_sUnion_family :
    shearStripLowerTriangle ⊆ ⋃₀ shearStripFamily := by
  intro p hp
  rcases hp with ⟨hp0, hp1⟩
  have hp0_pos : 0 < p 0 := hp0.1
  have hp0_ne : p 0 ≠ 0 := ne_of_gt hp0_pos
  let t : Set.Icc (0 : ℝ) 10 :=
    ⟨p 1 / p 0, by
      constructor
      · exact div_nonneg hp1.1.le hp0.1.le
      · exact le_of_lt ((div_lt_iff₀ hp0_pos).2 (by simpa using hp1.2))⟩
  refine mem_sUnion.2 ⟨shearStrip t.1, ⟨t, rfl⟩, ?_⟩
  constructor
  · have hp0_abs : |p 0| < (1 : ℝ) := by
      rw [abs_of_pos hp0_pos]
      exact hp0.2
    simpa using hp0_abs
  · have hflat : p 1 - t.1 * p 0 = 0 := by
      dsimp [t]
      field_simp [hp0_ne]
      ring_nf
    simp [hflat]

/-- The strip union stays inside the fixed rectangle. -/
private lemma sUnion_shearStripFamily_subset_boundingRectangle :
    ⋃₀ shearStripFamily ⊆ shearStripBoundingRectangle := by
  intro p hp
  rcases mem_sUnion.1 hp with ⟨U, hU, hpU⟩
  rcases hU with ⟨t, ht, rfl⟩
  rcases hpU with ⟨hp0, hp1⟩
  constructor
  · exact hp0
  · have ht_nonneg : 0 ≤ t.1 := t.2.1
    have hmul : |t.1 * p 0| ≤ 10 := by
      calc
        |t.1 * p 0| = |t.1| * |p 0| := by rw [abs_mul]
        _ = t.1 * |p 0| := by rw [abs_of_nonneg ht_nonneg]
        _ ≤ t.1 := by nlinarith [hp0]
        _ ≤ 10 := by nlinarith [t.2.2]
    have hsum : |p 1 - t.1 * p 0| + |t.1 * p 0| < 11 := by
      nlinarith
    have hdecomp : p 1 = (p 1 - t.1 * p 0) + t.1 * p 0 := by ring
    have habs : |p 1| ≤ |p 1 - t.1 * p 0| + |t.1 * p 0| := by
      have habs' := abs_add_le (p 1 - t.1 * p 0) (t.1 * p 0)
      rw [← hdecomp] at habs'
      exact habs'
    calc
      |p 1| ≤ |p 1 - t.1 * p 0| + |t.1 * p 0| := habs
      _ < 11 := hsum

/-- The strips are open, bounded and convex, contain zero, and their union has finite area at least five. -/
private lemma shearStripFamilySpec :
    IsOpenBoundedConvexFamily shearStripFamily ∧
      (∀ U ∈ shearStripFamily, (0 : Fin 2 → ℝ) ∈ U) ∧
      (5 : ℝ) ≤ volume.real (⋃₀ shearStripFamily) ∧
      HasFiniteUnionMeasure shearStripFamily := by
  have hrect_bounded : Bornology.IsBounded shearStripBoundingRectangle := by
    -- the bounding rectangle has uniform coordinate bounds `1` and `11`, so it has
    -- finite Lebesgue measure.
    refine bounded_of_coordinate_bounds (show (0 : ℝ) ≤ 11 by norm_num) ?_
    intro p hp
    exact ⟨by
      simpa [Real.norm_eq_abs] using (show |p 0| ≤ 11 by nlinarith [hp.1]), by
      simpa [Real.norm_eq_abs] using (show |p 1| ≤ 11 by nlinarith [hp.2])⟩
  have hfinite :
      HasFiniteUnionMeasure shearStripFamily := by
    refine lt_of_le_of_lt (measure_mono sUnion_shearStripFamily_subset_boundingRectangle)
      hrect_bounded.measure_lt_top
  have htriangle_le :
      volume.real shearStripLowerTriangle ≤ volume.real (⋃₀ shearStripFamily) := by
    exact measureReal_mono shearStripLowerTriangle_subset_sUnion_family hfinite.ne
  refine ⟨?_, (fun U hU ↦ zero_mem_shearStripFamily_member hU), ?_, hfinite⟩
  · -- each member is one of the explicitly verified strips `shearStrip t`.
    intro U hU
    rcases hU with ⟨t, ht, rfl⟩
    exact isOpenBoundedConvexSet_shearStrip t.2
  · -- the lower triangle sits inside the strip union, so its area gives a uniform
    -- lower bound for the whole union volume.
    simpa [volumeReal_shearStripLowerTriangle] using htriangle_le

/-- Any pairwise disjoint finite strip subfamily has total real volume
at most one strip volume. -/
private lemma sum_volumeReal_le_of_pairwiseDisjoint_shearStripSubfamily
    (s : Finset (Set (Fin 2 → ℝ))) (hs_subset : (↑s : Set (Set (Fin 2 → ℝ))) ⊆ shearStripFamily)
    (hs_disj : (↑s : Set (Set (Fin 2 → ℝ))).PairwiseDisjoint id) :
    s.sum (fun U ↦ volume.real U) ≤ (2 / 5 : ℝ) := by
  classical
  by_cases hs_empty : s = ∅
  · -- the empty case is immediate.
    simp [hs_empty]
    norm_num
  · rcases Finset.nonempty_iff_ne_empty.mpr hs_empty with ⟨U₀, hU₀⟩
    have hall : ∀ U ∈ s, U = U₀ := by
      -- every family member contains the origin, so pairwise disjointness forces a
      -- nonempty finite subfamily to collapse to one set.
      intro U hU
      by_cases hEq : U = U₀
      · exact hEq
      · have hdisj : Disjoint U U₀ :=
          hs_disj (by simpa using hU) (by simpa using hU₀) hEq
        have hzeroU : (0 : Fin 2 → ℝ) ∈ U :=
          zero_mem_shearStripFamily_member (hs_subset (by simpa using hU))
        have hzeroU₀ : (0 : Fin 2 → ℝ) ∈ U₀ :=
          zero_mem_shearStripFamily_member (hs_subset (by simpa using hU₀))
        exact False.elim ((Set.disjoint_left.mp hdisj) hzeroU hzeroU₀)
    have hs_singleton : s = {U₀} := by
      exact Finset.eq_singleton_iff_unique_mem.2 ⟨hU₀, hall⟩
    calc
      s.sum (fun U ↦ volume.real U) =
          ({U₀} : Finset (Set (Fin 2 → ℝ))).sum (fun U ↦ volume.real U) := by
        rw [hs_singleton]
      _ = volume.real U₀ := by simp
      _ = (2 / 5 : ℝ) := by
        rcases hs_subset (by simpa using hU₀) with ⟨t, ht, rfl⟩
        simpa using volumeReal_shearStrip t.1
    norm_num

/-- A positive copy of the horizontal strip is exactly a translated
axis-aligned rectangle. -/
private lemma mem_translate_smul_shearStrip_zero_iff {a p : Fin 2 → ℝ} {r : ℝ} (hr : 0 < r) :
    p ∈ ({a} : Set (Fin 2 → ℝ)) + r • shearStrip 0 ↔
      |p 0 - a 0| < r ∧ |p 1 - a 1| < r / 10 := by
  constructor
  · intro hp
    rcases mem_singleton_add_smul_iff.mp hp with ⟨c, hc, hp_eq⟩
    have hc0 : |c 0| < 1 := by simpa [shearStrip] using hc.1
    have hc1 : |c 1| < (1 / 10 : ℝ) := by simpa [shearStrip] using hc.2
    have hp0_eq : p 0 - a 0 = r * c 0 := by
      have hcoord := congrArg (fun q : Fin 2 → ℝ ↦ q 0) hp_eq
      simpa [Pi.smul_apply] using sub_eq_iff_eq_add'.2 hcoord
    have hp1_eq : p 1 - a 1 = r * c 1 := by
      have hcoord := congrArg (fun q : Fin 2 → ℝ ↦ q 1) hp_eq
      simpa [Pi.smul_apply] using sub_eq_iff_eq_add'.2 hcoord
    constructor
    · -- the first coordinate of a translated horizontal strip is controlled by the
      -- positive scaling factor `r`.
      have hmul : r * |c 0| < r * 1 := mul_lt_mul_of_pos_left hc0 hr
      simpa [hp0_eq, abs_mul, abs_of_pos hr, Pi.smul_apply] using hmul
    · -- the second coordinate bound scales in the same way, with the fixed strip
      -- thickness `1 / 10`.
      have hmul : r * |c 1| < r * (1 / 10 : ℝ) := mul_lt_mul_of_pos_left hc1 hr
      simpa [hp1_eq, abs_mul, abs_of_pos hr, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
        using hmul
  · rintro ⟨hp0, hp1⟩
    let c : Fin 2 → ℝ := fun i ↦ (p i - a i) / r
    have hc0 : |c 0| < 1 := by
      have hdiv : |p 0 - a 0| / r < 1 := by
        exact (div_lt_iff₀ hr).2 (by simpa [one_mul] using hp0)
      simpa [c, abs_div, abs_of_pos hr] using hdiv
    have hc1 : |c 1| < (1 / 10 : ℝ) := by
      have hdiv : |p 1 - a 1| / r < (1 / 10 : ℝ) := by
        exact (div_lt_iff₀ hr).2 (by
          simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hp1)
      simpa [c, abs_div, abs_of_pos hr] using hdiv
    refine mem_singleton_add_smul_iff.mpr ⟨c, by simpa [shearStrip] using And.intro hc0 hc1, ?_⟩
    ext i
    calc
      p i = a i + (p i - a i) := by ring
      _ = a i + r * ((p i - a i) / r) := by
            field_simp [hr.ne']
      _ = a i + r * c i := by simp [c]
      _ = (a + r • c) i := by simp [Pi.smul_apply]

/-- The horizontal strip `shearStrip 0` cannot be a positive
homothetic model for the slanted strip `shearStrip 1`. -/
private lemma shearStrip_zero_not_positiveHomotheticCopyOf_one :
    ¬ IsPositiveHomotheticCopyOf (shearStrip 0) (shearStrip 1) := by
  intro hcopy
  rcases hcopy with ⟨a, r, hr, hcopy_eq⟩
  let q0 : Fin 2 → ℝ := ![0, 0]
  let q1 : Fin 2 → ℝ := ![(1 / 2 : ℝ), (1 / 2 : ℝ)]
  let q2 : Fin 2 → ℝ := ![(1 / 2 : ℝ), (0 : ℝ)]
  have hq0_mem : q0 ∈ shearStrip 1 := by
    simp [q0, shearStrip]
  have hq1_mem : q1 ∈ shearStrip 1 := by
    norm_num [q1, shearStrip]
  have hq0_rect : |q0 0 - a 0| < r ∧ |q0 1 - a 1| < r / 10 := by
    rw [hcopy_eq] at hq0_mem
    exact mem_translate_smul_shearStrip_zero_iff hr |>.mp hq0_mem
  have hq1_rect : |q1 0 - a 0| < r ∧ |q1 1 - a 1| < r / 10 := by
    rw [hcopy_eq] at hq1_mem
    exact mem_translate_smul_shearStrip_zero_iff hr |>.mp hq1_mem
  have hq2_rect : |q2 0 - a 0| < r ∧ |q2 1 - a 1| < r / 10 := by
    -- the translated scaled horizontal strip is a rectangle, so combining the
    -- horizontal bound from `q1` and the vertical bound from `q0` puts `q2` inside it.
    constructor
    · simpa [q2, q1] using hq1_rect.1
    · simpa [q2, q0] using hq0_rect.2
  have hq2_mem : q2 ∈ shearStrip 1 := by
    rw [hcopy_eq]
    exact mem_translate_smul_shearStrip_zero_iff hr |>.mpr hq2_rect
  have hq2_not_mem : q2 ∉ shearStrip 1 := by
    norm_num [q2, shearStrip]
  exact hq2_not_mem hq2_mem

/-- There is a planar family of open bounded convex strips with finite union area and no
large disjoint selection. Two of its members are not positive homothetic copies. -/
theorem exists_planar_family_without_large_selection :
    ∃ 𝒰 : Set (Set (Fin 2 → ℝ)),
      IsOpenBoundedConvexFamily 𝒰 ∧
      HasFiniteUnionMeasure 𝒰 ∧
      ¬ HasLargeMeasureSelection 𝒰 ∧
      ∃ U ∈ 𝒰, ∃ V ∈ 𝒰, ¬ IsPositiveHomotheticCopyOf U V := by
  rcases shearStripFamilySpec with ⟨hfamily_open, _, hunion_lower, hfamily_fin⟩
  refine ⟨shearStripFamily, hfamily_open, hfamily_fin, ?_, ?_⟩
  · -- the explicit strip family defeats the large-selection conclusion because any
    -- pairwise disjoint finite subfamily has total volume at most one strip.
    intro hlarge
    rcases hlarge (1 / 5 : ℝ) (by norm_num) with ⟨s, hs_subset, hs_disj, hs_large⟩
    have hs_pairwise : (↑s : Set (Set (Fin 2 → ℝ))).PairwiseDisjoint id := by
      intro U hU V hV hUV
      exact hs_disj hU hV hUV
    have hs_upper :
        s.sum (fun U ↦ volume.real U) ≤ (2 / 5 : ℝ) :=
      sum_volumeReal_le_of_pairwiseDisjoint_shearStripSubfamily s hs_subset hs_pairwise
    have hthreshold_ge : (4 / 9 : ℝ) ≤
        ((1 - (1 / 5 : ℝ)) / (3 : ℝ) ^ 2) * volume.real (⋃₀ shearStripFamily) := by
      have hmul := mul_le_mul_of_nonneg_left hunion_lower (by norm_num : 0 ≤ (4 / 45 : ℝ))
      nlinarith
    have hthreshold_gt : (2 / 5 : ℝ) <
        ((1 - (1 / 5 : ℝ)) / (3 : ℝ) ^ 2) * volume.real (⋃₀ shearStripFamily) := by
      linarith
    have hs_lower : (2 / 5 : ℝ) < s.sum (fun U ↦ volume.real U) :=
      lt_trans hthreshold_gt hs_large
    exact (not_lt_of_ge hs_upper) hs_lower
  · -- the horizontal strip and a slanted strip both lie in the family, but the
    -- geometric obstruction lemma shows they are not positive homothetic copies of one another.
    refine ⟨shearStrip 0, ?_, shearStrip 1, ?_, shearStrip_zero_not_positiveHomotheticCopyOf_one⟩
    · refine ⟨⟨0, by constructor <;> norm_num⟩, rfl⟩
    · refine ⟨⟨1, by constructor <;> norm_num⟩, rfl⟩

/-- Coordinatewise bounds in `Fin d → ℝ` imply boundedness in the
sup norm. -/
private lemma bounded_of_coordinate_bounds_pi {d : ℕ} {s : Set (Fin d → ℝ)} {R : ℝ}
    (hR : 0 ≤ R) (hs : ∀ p ∈ s, ∀ i, ‖p i‖ ≤ R) :
    Bornology.IsBounded s := by
  -- in the finite product norm, the norm is the maximum of the coordinate norms.
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨R, ?_⟩
  intro p hp
  have hsup : Finset.univ.sup (fun i : Fin d ↦ ‖p i‖₊) ≤ ⟨R, hR⟩ := by
    apply Finset.sup_le
    intro i hi
    exact_mod_cast hs p hp i
  have hnorm : ‖p‖ ≤ R := by
    rw [Pi.norm_def]
    exact_mod_cast hsup
  simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm

/-- The open standard simplex in `Fin 5 → ℝ`. -/
private def standardOpenSimplexFive : Set (Fin 5 → ℝ) :=
  {z | (∀ i, 0 < z i) ∧ ∑ i, z i < 1}

/-- The closed standard simplex controlling the open model volume
bound. -/
private def standardClosedSimplexFive : Set (Fin 5 → ℝ) :=
  {z | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ 1}

/-- The translate family `{x + C | -x ∈ C}` attached to the open
standard simplex. -/
private def simplexTranslateFamily : Set (Set (Fin 5 → ℝ)) :=
  {U | ∃ x : Fin 5 → ℝ, -x ∈ standardOpenSimplexFive ∧ U = ({x} : Set (Fin 5 → ℝ)) + standardOpenSimplexFive}

/-- The fixed margin used in the quantitative simplex sign-cell lower
bound. -/
private noncomputable def simplexShrunkMargin : ℝ := (1 / 10000 : ℝ)

/-- The closed shrunk sign cell indexed by `S`. -/
private noncomputable def simplexShrunkSignCell (S : Finset (Fin 5)) : Set (Fin 5 → ℝ) :=
  {z | (∀ i ∈ S, simplexShrunkMargin ≤ z i) ∧
      (∀ i ∉ S, simplexShrunkMargin ≤ -z i) ∧
      (Finset.sum S fun i ↦ z i) ≤ 1 - simplexShrunkMargin ∧
      (Finset.sum Sᶜ fun i ↦ -z i) ≤ 1 - simplexShrunkMargin}

/-- The open simplex sits inside the closed simplex. -/
private lemma standardOpenSimplexFive_subset_closed :
    standardOpenSimplexFive ⊆ standardClosedSimplexFive := by
  -- replacing strict inequalities by weak ones gives the closed simplex.
  intro z hz
  rcases hz with ⟨hz_pos, hz_sum⟩
  exact ⟨fun i ↦ (hz_pos i).le, hz_sum.le⟩

/-- The closed simplex has real volume `1 / 120`. -/
private lemma volumeReal_standardClosedSimplexFive :
    volume.real standardClosedSimplexFive = (1 / 120 : ℝ) := by
  -- this is the `m = 5`, `a = 1` case of the positive-simplex volume formula.
  simpa [standardClosedSimplexFive, show Nat.factorial 5 = 120 by decide] using
    volumeReal_positiveSimplex_eq_pow_div_factorial 5 1 (by positivity)

/-- The open simplex is open, bounded, convex, and not
origin-symmetric. -/
private lemma standardOpenSimplexFiveSpec :
    IsOpenBoundedConvexSet standardOpenSimplexFive ∧
      ¬ IsOriginSymmetric standardOpenSimplexFive := by
  have hcoord_open : IsOpen {z : Fin 5 → ℝ | ∀ i, 0 < z i} := by
    -- the coordinatewise positivity region is a finite intersection of open
    -- coordinate half-spaces.
    rw [show {z : Fin 5 → ℝ | ∀ i, 0 < z i} =
      ⋂ i ∈ (Finset.univ : Finset (Fin 5)), {z : Fin 5 → ℝ | 0 < z i} by
      ext z
      simp]
    exact isOpen_biInter_finset fun i _ ↦
      (continuous_apply i).isOpen_preimage _ isOpen_Ioi
  have hsum_open : IsOpen {z : Fin 5 → ℝ | ∑ i, z i < 1} := by
    -- the simplex cutoff is an open half-space for the continuous sum map.
    exact (by
      continuity :
        Continuous fun z : Fin 5 → ℝ ↦ ∑ i, z i).isOpen_preimage _ isOpen_Iio
  have hbounded : Bornology.IsBounded standardOpenSimplexFive := by
    -- every coordinate is positive and bounded above by the total simplex sum, so
    -- all coordinates lie in `(-1, 1)`.
    refine bounded_of_coordinate_bounds_pi (show (0 : ℝ) ≤ 1 by norm_num) ?_
    intro z hz i
    rcases hz with ⟨hz_pos, hz_sum_lt⟩
    have hz_sum_nonneg : 0 ≤ ∑ j, z j := by
      refine Finset.sum_nonneg ?_
      intro j hj
      exact (hz_pos j).le
    have hzi_lt_one : z i < 1 := lt_of_le_of_lt (Finset.single_le_sum (fun j _ ↦ (hz_pos j).le) (by
      simp)) hz_sum_lt
    have hzi_nonneg : 0 ≤ z i := (hz_pos i).le
    rw [Real.norm_eq_abs, abs_of_nonneg hzi_nonneg]
    linarith
  have hconvex : Convex ℝ standardOpenSimplexFive := by
    -- convex combinations preserve coordinate positivity and keep the total sum
    -- below `1` because both simplex sums are already `< 1`.
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx_pos, hx_sum⟩
    rcases hy with ⟨hy_pos, hy_sum⟩
    constructor
    · intro i
      -- one positive coordinate survives because `a + b = 1` with both weights
      -- nonnegative, so they cannot both vanish.
      change 0 < a * x i + b * y i
      have hab_pos : 0 < a ∨ 0 < b := by
        by_cases ha_zero : a = 0
        · right
          linarith
        · left
          exact lt_of_le_of_ne ha (Ne.symm ha_zero)
      cases hab_pos with
      | inl ha_pos =>
          have hax : 0 < a * x i := mul_pos ha_pos (hx_pos i)
          have hby : 0 ≤ b * y i := mul_nonneg hb (hy_pos i).le
          linarith
      | inr hb_pos =>
          have hax : 0 ≤ a * x i := mul_nonneg ha (hx_pos i).le
          have hby : 0 < b * y i := mul_pos hb_pos (hy_pos i)
          linarith
    · have hsum_eq :
          ∑ i, (a • x + b • y) i = a * (∑ i, x i) + b * (∑ i, y i) := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
      rw [hsum_eq]
      have hab_pos : 0 < a ∨ 0 < b := by
        by_cases ha_zero : a = 0
        · right
          linarith
        · left
          exact lt_of_le_of_ne ha (Ne.symm ha_zero)
      have hx_sum_le : ∑ i, x i ≤ 1 := hx_sum.le
      have hy_sum_le : ∑ i, y i ≤ 1 := hy_sum.le
      cases hab_pos with
      | inl ha_pos =>
          have hax : a * (∑ i, x i) < a * 1 := mul_lt_mul_of_pos_left hx_sum ha_pos
          have hby : b * (∑ i, y i) ≤ b * 1 := mul_le_mul_of_nonneg_left hy_sum_le hb
          have hlt : a * (∑ i, x i) + b * (∑ i, y i) < a * 1 + b * 1 :=
            add_lt_add_of_lt_of_le hax hby
          simpa [hab] using hlt
      | inr hb_pos =>
          have hax : a * (∑ i, x i) ≤ a * 1 := mul_le_mul_of_nonneg_left hx_sum_le ha
          have hby : b * (∑ i, y i) < b * 1 := mul_lt_mul_of_pos_left hy_sum hb_pos
          have hlt : a * (∑ i, x i) + b * (∑ i, y i) < a * 1 + b * 1 :=
            add_lt_add_of_le_of_lt hax hby
          simpa [hab] using hlt
  refine ⟨⟨?_, hbounded, hconvex⟩, ?_⟩
  · -- the open simplex is the intersection of the open positivity region with the
    -- open sum half-space.
    simpa [standardOpenSimplexFive, ofPred_and] using hcoord_open.inter hsum_open
  · -- the constant vector `1/10` belongs to the simplex, but its negation fails the
    -- positivity condition, so the model is not origin-symmetric.
    intro hsymm
    let z : Fin 5 → ℝ := fun _ ↦ (1 / 10 : ℝ)
    have hz_mem : z ∈ standardOpenSimplexFive := by
      constructor
      · intro i
        norm_num [z]
      · norm_num [z]
    have hneg_mem : -z ∈ standardOpenSimplexFive := hsymm hz_mem
    have hneg_pos := hneg_mem.1 0
    norm_num [z] at hneg_pos

/-- Every member of the simplex translate family contains the origin
and has real volume at most `1 / 120`. -/
private lemma simplexTranslateFamilyMemberSpec
    {U : Set (Fin 5 → ℝ)} (hU : U ∈ simplexTranslateFamily) :
    (0 : Fin 5 → ℝ) ∈ U ∧ volume.real U ≤ (1 / 120 : ℝ) := by
  rcases hU with ⟨x, hx, rfl⟩
  have hmeas : MeasurableSet standardOpenSimplexFive := standardOpenSimplexFiveSpec.1.1.measurableSet
  have hclosed_fin : volume standardClosedSimplexFive ≠ ⊤ := by
    -- the closed simplex already has explicit finite real volume `1 / 120`.
    intro htop
    have hzero : volume.real standardClosedSimplexFive = 0 := by
      simp [measureReal_def, htop]
    linarith [volumeReal_standardClosedSimplexFive]
  have hopen_le :
      volume.real standardOpenSimplexFive ≤ (1 / 120 : ℝ) := by
    -- the open simplex sits inside the closed simplex of known volume.
    rw [← volumeReal_standardClosedSimplexFive]
    exact measureReal_mono standardOpenSimplexFive_subset_closed hclosed_fin
  constructor
  · -- the defining translate vector is chosen so that `0 = x + (-x)` lies in the
    -- translated simplex copy.
    refine ⟨x, by simp, -x, hx, ?_⟩
    simp
  · -- translation preserves real volume, so the same `1 / 120` upper bound applies
    -- to every family member.
    calc
      volume.real (({x} : Set (Fin 5 → ℝ)) + standardOpenSimplexFive)
          = volume.real (({x} : Set (Fin 5 → ℝ)) + (1 : ℝ) • standardOpenSimplexFive) := by
              simp
      _ = (1 : ℝ) ^ 5 * volume.real standardOpenSimplexFive := by
            simpa using translatedSmul_volumeReal hmeas x (show (0 : ℝ) < 1 by norm_num)
      _ = volume.real standardOpenSimplexFive := by simp
      _ ≤ (1 / 120 : ℝ) := hopen_le

/-- The simplex translate family is a common-model family with finite
union measure. -/
private lemma simplexTranslateFamilySpec :
    IsAsymmetricCommonHomotheticModel standardOpenSimplexFive simplexTranslateFamily ∧
      HasFiniteUnionMeasure simplexTranslateFamily := by
  refine ⟨?_, ?_⟩
  · -- every family member is a translate of the same open simplex by scale `1`,
    -- and the simplex was already shown to be non-symmetric.
    refine ⟨standardOpenSimplexFiveSpec.1, standardOpenSimplexFiveSpec.2, ?_⟩
    intro U hU
    rcases hU with ⟨x, hx, rfl⟩
    exact ⟨x, 1, by norm_num, by simp⟩
  · let box : Set (Fin 5 → ℝ) := {z | ∀ i, |z i| < 1}
    have hbox_bounded : Bornology.IsBounded box := by
      -- the open unit box has uniform coordinate bound `1`, hence finite volume.
      refine bounded_of_coordinate_bounds_pi (show (0 : ℝ) ≤ 1 by norm_num) ?_
      intro z hz i
      rw [Real.norm_eq_abs]
      exact (hz i).le
    have hsubset_box : ⋃₀ simplexTranslateFamily ⊆ box := by
      -- points in the union are differences of two simplex points, so every
      -- coordinate lies in `(-1, 1)`.
      intro z hz
      rcases mem_sUnion.1 hz with ⟨U, hU, hzU⟩
      rcases hU with ⟨c, hc, hU_eq⟩
      have hzU' : z ∈ ({c} : Set (Fin 5 → ℝ)) + standardOpenSimplexFive := by
        simpa [hU_eq] using hzU
      rcases hzU' with ⟨x, hx, y, hy, hzy⟩
      rcases hx with rfl
      intro i
      have hy_pos : 0 < y i := hy.1 i
      have hy_lt_one : y i < 1 := by
        exact lt_of_le_of_lt
          (Finset.single_le_sum (fun j _ ↦ (hy.1 j).le) (by simp))
          hy.2
      have hx_pos : 0 < (-x) i := hc.1 i
      have hx_lt_one : (-x) i < 1 := by
        exact lt_of_le_of_lt
          (Finset.single_le_sum (fun j _ ↦ (hc.1 j).le) (by simp))
          hc.2
      have hzi : z i = y i - (-x i) := by
        have hcoord : z i = x i + y i := by
          simpa using (congrArg (fun w : Fin 5 → ℝ ↦ w i) hzy).symm
        calc
          z i = x i + y i := hcoord
          _ = y i - (-x i) := by ring
      rw [abs_lt]
      constructor
      · have hlow : -1 < y i - (-x i) := by
          have hnegx_gt : -1 < -(-x i) := by
            simpa using neg_lt_neg hx_lt_one
          have htmp : -1 + 0 < -(-x i) + y i := add_lt_add hnegx_gt hy_pos
          simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using htmp
        simpa [hzi] using hlow
      · have hhigh : y i - (-x i) < 1 := by
          have hnegx_lt : -(-x i) < 0 := by
            simpa using neg_lt_neg hx_pos
          have htmp : y i + -(-x i) < 1 + 0 := add_lt_add hy_lt_one hnegx_lt
          simpa [sub_eq_add_neg, add_assoc] using htmp
        simpa [hzi] using hhigh
    exact lt_of_le_of_lt (measure_mono hsubset_box) hbox_bounded.measure_lt_top

/-- Any finite pairwise disjoint simplex-translate subfamily has total
real volume at most `1 / 120`. -/
private lemma simplexTranslateFamilySelectionBound
    (s : Finset (Set (Fin 5 → ℝ))) (hs_subset : (↑s : Set (Set (Fin 5 → ℝ))) ⊆ simplexTranslateFamily)
    (hs_disj : (↑s : Set (Set (Fin 5 → ℝ))).PairwiseDisjoint id) :
    s.sum (fun U ↦ volume.real U) ≤ (1 / 120 : ℝ) := by
  classical
  by_cases hs_empty : s = ∅
  · -- the empty selection contributes zero volume.
    simp [hs_empty]
  · rcases Finset.nonempty_iff_ne_empty.mpr hs_empty with ⟨U₀, hU₀⟩
    have hall : ∀ U ∈ s, U = U₀ := by
      -- every family member contains `0`, so pairwise disjointness forces any
      -- nonempty finite subfamily to collapse to one set.
      intro U hU
      by_cases hEq : U = U₀
      · exact hEq
      · have hdisj : Disjoint U U₀ :=
          hs_disj (by simpa using hU) (by simpa using hU₀) hEq
        have hzeroU : (0 : Fin 5 → ℝ) ∈ U :=
          (simplexTranslateFamilyMemberSpec (hs_subset (by simpa using hU))).1
        have hzeroU₀ : (0 : Fin 5 → ℝ) ∈ U₀ :=
          (simplexTranslateFamilyMemberSpec (hs_subset (by simpa using hU₀))).1
        exact False.elim ((Set.disjoint_left.mp hdisj) hzeroU hzeroU₀)
    have hs_singleton : s = {U₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨hU₀, hall⟩
    calc
      s.sum (fun U ↦ volume.real U)
          = ({U₀} : Finset (Set (Fin 5 → ℝ))).sum (fun U ↦ volume.real U) := by
              rw [hs_singleton]
      _ = volume.real U₀ := by simp
      _ ≤ (1 / 120 : ℝ) := (simplexTranslateFamilyMemberSpec (hs_subset (by simpa using hU₀))).2

/-- Distinct sign cells are disjoint because they impose incompatible
strict signs on at least one coordinate. -/
private lemma simplexShrunkSignCell_pairwiseDisjoint :
    PairwiseDisjoint (↑(Finset.univ.powerset : Finset (Finset (Fin 5)))) simplexShrunkSignCell := by
  intro S hS T hT hST
  change Disjoint (simplexShrunkSignCell S) (simplexShrunkSignCell T)
  rw [Set.disjoint_left]
  intro z hzS hzT
  have hmargin_pos : 0 < simplexShrunkMargin := by
    norm_num [simplexShrunkMargin]
  have hdiff : ∃ i : Fin 5, ¬ (i ∈ S ↔ i ∈ T) := by
    by_contra hnodiff
    apply hST
    ext i
    exact not_not.mp (not_exists.mp hnodiff i)
  rcases hdiff with ⟨i, hi⟩
  rcases hzS with ⟨hzS_pos, hzS_neg, -, -⟩
  rcases hzT with ⟨hzT_pos, hzT_neg, -, -⟩
  by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T
  · exact (hi (by simp [hiS, hiT])).elim
  · have hz_lower : simplexShrunkMargin ≤ z i := hzS_pos i hiS
    have hz_upper : simplexShrunkMargin ≤ -z i := hzT_neg i hiT
    linarith
  · have hz_lower : simplexShrunkMargin ≤ z i := hzT_pos i hiT
    have hz_upper : simplexShrunkMargin ≤ -z i := hzS_neg i hiS
    linarith
  · exact (hi (by simp [hiS, hiT])).elim

/-- Every shrunk sign cell lies inside the simplex translate union. -/
private lemma simplexShrunkSignCell_subset_sUnion_family
    (S : Finset (Fin 5)) :
    simplexShrunkSignCell S ⊆ ⋃₀ simplexTranslateFamily := by
  intro z hz
  rcases hz with ⟨hz_pos, hz_neg, hz_sum_pos, hz_sum_neg⟩
  let δ : ℝ := simplexShrunkMargin / 10
  let u : Fin 5 → ℝ := fun i ↦ if i ∈ S then z i + δ else δ
  let v : Fin 5 → ℝ := fun i ↦ if i ∈ S then δ else -z i + δ
  have hmargin_pos : 0 < simplexShrunkMargin := by
    norm_num [simplexShrunkMargin]
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    positivity
  have hu_pos : ∀ i, 0 < u i := by
    -- every positive-block coordinate stays above the cell margin, and every other
    -- coordinate is the auxiliary bump `δ`.
    intro i
    by_cases hi : i ∈ S
    · dsimp [u]
      rw [ite_eq_left hi]
      linarith [hz_pos i hi, hδ_pos]
    · dsimp [u]
      rw [ite_eq_right hi]
      exact hδ_pos
  have hv_pos : ∀ i, 0 < v i := by
    -- on the negative block, the cell gives a lower bound on `-z i`, and on the
    -- positive block we again use the auxiliary bump `δ`.
    intro i
    by_cases hi : i ∈ S
    · dsimp [v]
      rw [ite_eq_left hi]
      exact hδ_pos
    · dsimp [v]
      rw [ite_eq_right hi]
      linarith [hz_neg i hi, hδ_pos]
  have hu_sum : (∑ i, u i) = (Finset.sum S fun i ↦ z i) + (5 : ℝ) * δ := by
    -- `u` contributes the `S`-sum of `z` plus one copy of `δ` in every coordinate.
    rw [show (∑ i, u i) = ∑ i, ((if i ∈ S then z i else 0) + δ) by
      refine Finset.sum_congr rfl ?_
      intro i hi
      by_cases hiS : i ∈ S <;> simp [u, hiS, add_comm, add_left_comm, add_assoc]]
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem]
    simp [δ, Finset.card_univ]
  have hv_sum : (∑ i, v i) = (Finset.sum Sᶜ fun i ↦ -z i) + (5 : ℝ) * δ := by
    -- the same decomposition works for the negative block after taking `-z`.
    rw [show (∑ i, v i) = ∑ i, ((if i ∈ Sᶜ then -z i else 0) + δ) by
      refine Finset.sum_congr rfl ?_
      intro i hi
      by_cases hiS : i ∈ S <;> simp [v, hiS, add_comm, add_left_comm, add_assoc]]
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem]
    simp [δ, Finset.card_univ]
  have hu_sum_lt : ∑ i, u i < 1 := by
    calc
      ∑ i, u i = (Finset.sum S fun i ↦ z i) + (5 : ℝ) * δ := hu_sum
      _ ≤ (1 - simplexShrunkMargin) + (5 : ℝ) * δ := by gcongr
      _ = 1 - simplexShrunkMargin / 2 := by
            dsimp [δ, simplexShrunkMargin]
            ring
      _ < 1 := by linarith
  have hv_sum_lt : ∑ i, v i < 1 := by
    calc
      ∑ i, v i = (Finset.sum Sᶜ fun i ↦ -z i) + (5 : ℝ) * δ := hv_sum
      _ ≤ (1 - simplexShrunkMargin) + (5 : ℝ) * δ := by gcongr
      _ = 1 - simplexShrunkMargin / 2 := by
            dsimp [δ, simplexShrunkMargin]
            ring
      _ < 1 := by linarith
  have hu_mem : u ∈ standardOpenSimplexFive := ⟨hu_pos, hu_sum_lt⟩
  have hv_mem : v ∈ standardOpenSimplexFive := ⟨hv_pos, hv_sum_lt⟩
  have hz_eq : z = -v + u := by
    -- the two auxiliary simplex points were chosen so that their difference is
    -- exactly the original sign-cell point.
    ext i
    by_cases hi : i ∈ S <;> simp [u, v, hi, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
  refine mem_sUnion.2 ⟨({-v} : Set (Fin 5 → ℝ)) + standardOpenSimplexFive, ?_, ?_⟩
  · -- `-v` is an allowed translate center because `v` itself lies in the open
    -- simplex.
    exact ⟨-v, by simpa using hv_mem, rfl⟩
  · -- the sign-cell point is exactly the translate center plus the positive simplex
    -- point `u`.
    refine ⟨-v, by simp, u, hu_mem, ?_⟩
    exact hz_eq.symm

/-- Summing over the subtype of elements of `S` agrees with summing
over the finite set `S` itself. -/
private lemma sum_subtype_mem_eq_sum
    (S : Finset (Fin 5)) (z : Fin 5 → ℝ) :
    (Finset.univ.sum fun i : (Subtype fun i : Fin 5 ↦ i ∈ S) ↦ z i) = S.sum z := by
  -- `S.attach` enumerates the subtype `i ∈ S`, so both finite sums have the same
  -- terms.
  rw [← Finset.attach_eq_univ]
  exact S.sum_attach fun i ↦ z i

/-- Summing over the subtype of indices outside `S` agrees with the
sum over the finset complement `Sᶜ`. -/
private lemma sum_subtype_notMem_eq_sum_compl
    (S : Finset (Fin 5)) (z : Fin 5 → ℝ) :
    (Finset.univ.sum fun i : (Subtype fun i : Fin 5 ↦ i ∉ S) ↦ z i) = Sᶜ.sum z := by
  classical
  let e : ({i : Fin 5 // i ∉ S}) ≃ ({i : Fin 5 // i ∈ Sᶜ}) :=
    Equiv.subtypeEquivRight fun i ↦ by simp
  -- Route correction: the old route tried to let Lean identify `{i // i ∉ S}` with
  -- `{i // i ∈ Sᶜ}` definitionally; this explicit equivalence is the stable bridge.
  calc
    (Finset.univ.sum fun i : (Subtype fun i : Fin 5 ↦ i ∉ S) ↦ z i)
        = Finset.univ.sum fun j : ↥Sᶜ ↦ z j := by
            simpa [e] using (e.sum_comp fun j : ↥Sᶜ ↦ z j)
    _ = Sᶜ.sum z := by
          rw [← Finset.attach_eq_univ]
          exact Sᶜ.sum_attach fun i ↦ z i

/-- The subtype indexed by `S` has cardinality `S.card`. -/
private lemma card_subtype_mem_eq_card
    (S : Finset (Fin 5)) :
    Fintype.card ({i : Fin 5 // i ∈ S}) = S.card := by
  -- the subtype is exactly the finite set `S` viewed as an attached finset.
  simpa using
    (Fintype.card_ofFinset (p := {i : Fin 5 | i ∈ S}) S fun i ↦ by simp)

/-- The subtype indexed by `i ∉ S` has cardinality `5 - S.card`. -/
private lemma card_subtype_notMem_eq_card_compl
    (S : Finset (Fin 5)) :
    Fintype.card ({i : Fin 5 // i ∉ S}) = 5 - S.card := by
  classical
  let e : ({i : Fin 5 // i ∉ S}) ≃ ({i : Fin 5 // i ∈ Sᶜ}) :=
    Equiv.subtypeEquivRight fun i ↦ by simp
  -- first replace the complement subtype by the literal subtype of `Sᶜ`, then use
  -- the standard `Finset.card_compl` identity in `Fin 5`.
  calc
    Fintype.card {i // i ∉ S} = Fintype.card {i // i ∈ Sᶜ} := Fintype.card_congr e
    _ = Sᶜ.card := card_subtype_mem_eq_card Sᶜ
    _ = 5 - S.card := by simpa using (Finset.card_compl S)

/-- Every shrunk sign cell is measurable. -/
private lemma simplexShrunkSignCell_measurableSet
    (S : Finset (Fin 5)) :
    MeasurableSet (simplexShrunkSignCell S) := by
  have hpos :
      MeasurableSet {z : Fin 5 → ℝ | ∀ i ∈ S, simplexShrunkMargin ≤ z i} := by
    -- the positive-block constraints are a finite intersection of coordinate
    -- half-spaces.
    rw [show {z : Fin 5 → ℝ | ∀ i ∈ S, simplexShrunkMargin ≤ z i} =
      ⋂ i ∈ S, {z : Fin 5 → ℝ | simplexShrunkMargin ≤ z i} by
      ext z
      simp]
    exact (isClosed_biInter fun i hi ↦
      isClosed_Ici.preimage (continuous_apply i)).measurableSet
  have hneg :
      MeasurableSet {z : Fin 5 → ℝ | ∀ i ∉ S, simplexShrunkMargin ≤ -z i} := by
    -- the negative-block constraints are the same finite-intersection argument
    -- after composing each coordinate projection with negation.
    rw [show {z : Fin 5 → ℝ | ∀ i ∉ S, simplexShrunkMargin ≤ -z i} =
      ⋂ i ∈ Sᶜ, {z : Fin 5 → ℝ | simplexShrunkMargin ≤ -z i} by
      ext z
      simp]
    exact (isClosed_biInter fun i hi ↦
      isClosed_Ici.preimage (continuous_neg.comp (continuous_apply i))).measurableSet
  have hsumPos :
      MeasurableSet {z : Fin 5 → ℝ | (Finset.sum S fun i ↦ z i) ≤ 1 - simplexShrunkMargin} := by
    -- the partial coordinate sum is continuous, so its lower half-space is
    -- measurable.
    exact (by
      continuity :
        Continuous fun z : Fin 5 → ℝ ↦ Finset.sum S fun i ↦ z i).measurable measurableSet_Iic
  have hsumNeg :
      MeasurableSet
        {z : Fin 5 → ℝ | (Finset.sum Sᶜ fun i ↦ -z i) ≤ 1 - simplexShrunkMargin} := by
    -- the same continuity argument applies to the complementary negative-block sum.
    exact (by
      continuity :
        Continuous fun z : Fin 5 → ℝ ↦ Finset.sum Sᶜ fun i ↦ -z i).measurable measurableSet_Iic
  -- the sign cell is the intersection of the two blockwise lower-bound regions and
  -- the two blockwise simplex-sum sublevels.
  have hcell :
      simplexShrunkSignCell S =
        {z : Fin 5 → ℝ | ∀ i ∈ S, simplexShrunkMargin ≤ z i} ∩
          ({z : Fin 5 → ℝ | ∀ i ∉ S, simplexShrunkMargin ≤ -z i} ∩
            ({z : Fin 5 → ℝ | (Finset.sum S fun i ↦ z i) ≤ 1 - simplexShrunkMargin} ∩
              {z : Fin 5 → ℝ | (Finset.sum Sᶜ fun i ↦ -z i) ≤ 1 - simplexShrunkMargin})) := by
    ext z
    simp [simplexShrunkSignCell, and_assoc]
  rw [hcell]
  exact hpos.inter (hneg.inter (hsumPos.inter hsumNeg))

/-- Splitting coordinates by membership in `S` turns sign-cell
membership into independent shifted-simplex constraints on the two subtype blocks. -/
private lemma simplexShrunkSignCell_splitMem_iff
    (S : Finset (Fin 5)) (z : Fin 5 → ℝ) :
    let e :
        (Fin 5 → ℝ) ≃ᵐ (({i : Fin 5 // i ∈ S} → ℝ) × ({i : Fin 5 // i ∉ S} → ℝ)) :=
      MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin 5 ↦ ℝ) (fun i ↦ i ∈ S)
    let A : Set ({i : Fin 5 // i ∈ S} → ℝ) :=
      {x | (∀ i, simplexShrunkMargin ≤ x i) ∧ ∑ i, x i ≤ 1 - simplexShrunkMargin}
    let B : Set ({i : Fin 5 // i ∉ S} → ℝ) :=
      {y | (∀ i, simplexShrunkMargin ≤ -y i) ∧ ∑ i, -y i ≤ 1 - simplexShrunkMargin}
    e z ∈ A ×ˢ B ↔ z ∈ simplexShrunkSignCell S := by
  -- after one coordinate split, the two blockwise inequalities are literally the
  -- sign-cell conditions, and the subtype sums reduce with the dedicated summation bridges.
  constructor
  · rintro ⟨hx, hy⟩
    rcases hx with ⟨hx_lower, hx_sum⟩
    rcases hy with ⟨hy_lower, hy_sum⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      exact hx_lower ⟨i, hi⟩
    · intro i hi
      exact hy_lower ⟨i, hi⟩
    · simpa [Finset.sum_attach] using hx_sum
    · simpa [sum_subtype_notMem_eq_sum_compl] using hy_sum
  · rintro ⟨hz_pos, hz_neg, hz_sum_pos, hz_sum_neg⟩
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro i
        exact hz_pos i i.property
      · simpa [Finset.sum_attach] using hz_sum_pos
    · refine ⟨?_, ?_⟩
      · intro i
        exact hz_neg i i.property
      · simpa [sum_subtype_notMem_eq_sum_compl] using hz_sum_neg

/-- The finite product Lebesgue measure is independent of the chosen
`Fintype` witness. -/
private lemma measurePiInstIrrel {ι : Type*} (inst₁ inst₂ : Fintype ι) :
    @Measure.pi ι (fun _ ↦ ℝ) inst₁ (fun _ ↦ borel ℝ) (fun _ ↦ (volume : Measure ℝ)) =
      @Measure.pi ι (fun _ ↦ ℝ) inst₂ (fun _ ↦ borel ℝ) (fun _ ↦ (volume : Measure ℝ)) := by
  cases Subsingleton.elim inst₂ inst₁
  rfl

/-- Lebesgue volume on a finite function space is independent of the
chosen `Fintype` witness. -/
private lemma volumePiInstIrrel {ι : Type*} (inst₁ inst₂ : Fintype ι) :
    @volume (ι → ℝ) (@MeasureSpace.pi ι inst₁ (fun _ ↦ ℝ) (fun _ ↦ Real.measureSpace)) =
      @volume (ι → ℝ) (@MeasureSpace.pi ι inst₂ (fun _ ↦ ℝ) (fun _ ↦ Real.measureSpace)) := by
  -- finite product Lebesgue measure depends only on the underlying finite type, so
  -- the two `Fintype` structures are compared at the explicit `Measure.pi` level.
  change
    @Measure.pi ι (fun _ ↦ ℝ) inst₁ (fun _ ↦ borel ℝ) (fun _ ↦ (volume : Measure ℝ)) =
      @Measure.pi ι (fun _ ↦ ℝ) inst₂ (fun _ ↦ borel ℝ) (fun _ ↦ (volume : Measure ℝ))
  exact measurePiInstIrrel inst₁ inst₂

/-- The split-product volume only depends on the underlying subtype,
not on whether the positive block uses `Subtype.fintype` or `Finset.Subtype.fintype`. -/
private lemma splitProductVolumeEqFinsetSubtypeVolume (S : Finset (Fin 5)) :
    @volume ((↥S → ℝ) × ({ i : Fin 5 // i ∉ S } → ℝ))
        (@Measure.prod.measureSpace (↥S → ℝ) ({ i : Fin 5 // i ∉ S } → ℝ)
          (@MeasureSpace.pi (↥S)
            (Subtype.fintype (fun i : Fin 5 ↦ i ∈ S))
            (fun _ ↦ ℝ) (fun _ ↦ Real.measureSpace))
          MeasureSpace.pi) =
      @volume ((↥S → ℝ) × ({ i : Fin 5 // i ∉ S } → ℝ))
        (@Measure.prod.measureSpace (↥S → ℝ) ({ i : Fin 5 // i ∉ S } → ℝ)
          (@MeasureSpace.pi (↥S)
            (Finset.Subtype.fintype S)
            (fun _ ↦ ℝ) (fun _ ↦ Real.measureSpace))
          MeasureSpace.pi) := by
  -- once the first block volumes are identified by instance irrelevance, the
  -- enclosing product-space volumes agree definitionally.
  have hpi :
      @volume (↥S → ℝ)
          (@MeasureSpace.pi (↥S)
            (Subtype.fintype (fun i : Fin 5 ↦ i ∈ S))
            (fun _ ↦ ℝ) (fun _ ↦ Real.measureSpace)) =
        @volume (↥S → ℝ)
          (@MeasureSpace.pi (↥S)
            (Finset.Subtype.fintype S)
            (fun _ ↦ ℝ) (fun _ ↦ Real.measureSpace)) :=
    volumePiInstIrrel
      (ι := ↥S)
      (Subtype.fintype (fun i : Fin 5 ↦ i ∈ S))
      (Finset.Subtype.fintype S)
  change
    (@volume (↥S → ℝ)
        (@MeasureSpace.pi (↥S)
          (Subtype.fintype (fun i : Fin 5 ↦ i ∈ S))
          (fun _ ↦ ℝ) (fun _ ↦ Real.measureSpace))).prod
      (volume : Measure ({ i : Fin 5 // i ∉ S } → ℝ)) =
    (@volume (↥S → ℝ)
        (@MeasureSpace.pi (↥S)
          (Finset.Subtype.fintype S)
          (fun _ ↦ ℝ) (fun _ ↦ Real.measureSpace))).prod
      (volume : Measure ({ i : Fin 5 // i ∉ S } → ℝ))
  exact congrArg
    (fun μ : Measure (↥S → ℝ) ↦ μ.prod (volume : Measure ({ i : Fin 5 // i ∉ S } → ℝ)))
    hpi

/-- Each shrunk sign cell has the product volume dictated by its
positive and negative coordinate blocks. -/
private lemma volumeReal_simplexShrunkSignCell
    (S : Finset (Fin 5)) :
    volume.real (simplexShrunkSignCell S) =
      ((1 - ((S.card : ℝ) + 1) * simplexShrunkMargin) ^ S.card / (Nat.factorial S.card : ℝ)) *
        ((1 - (((5 - S.card : ℕ) : ℝ) + 1) * simplexShrunkMargin) ^ (5 - S.card) /
          (Nat.factorial (5 - S.card) : ℝ)) := by
  let e :
      (Fin 5 → ℝ) ≃ᵐ
        ((Subtype (fun i : Fin 5 ↦ i ∈ S) → ℝ) × (Subtype (fun i : Fin 5 ↦ i ∉ S) → ℝ)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin 5 ↦ ℝ) (fun i ↦ i ∈ S)
  let A : Set (Subtype (fun i : Fin 5 ↦ i ∈ S) → ℝ) :=
    {x | (∀ i, simplexShrunkMargin ≤ x i) ∧ ∑ i, x i ≤ 1 - simplexShrunkMargin}
  let B : Set (Subtype (fun i : Fin 5 ↦ i ∉ S) → ℝ) :=
    {y | (∀ i, simplexShrunkMargin ≤ -y i) ∧ ∑ i, -y i ≤ 1 - simplexShrunkMargin}
  -- Route correction: the stable bridge is the one-shot split `e`; both block volumes stay on the
  -- subtype coordinate spaces, so no later reindexing transport is needed.
  have hpreimage : e ⁻¹' (A ×ˢ B) = simplexShrunkSignCell S := by
    ext z
    simpa [e, A, B] using (simplexShrunkSignCell_splitMem_iff S z)
  have hA_meas : MeasurableSet A := by
    -- the positive block is exactly a shifted simplex on the `S`-coordinates.
    dsimp [A]
    exact measurableSet_shiftedPositiveSimplex
      ({i : Fin 5 // i ∈ S}) simplexShrunkMargin (1 - simplexShrunkMargin)
  have hB_meas : MeasurableSet B := by
    -- the negative block has the same shifted-simplex shape after negating the
    -- coordinates.
    let Bpos : Set (Subtype (fun i : Fin 5 ↦ i ∉ S) → ℝ) :=
      {y | (∀ i, simplexShrunkMargin ≤ y i) ∧ ∑ i, y i ≤ 1 - simplexShrunkMargin}
    have hBpos : MeasurableSet Bpos := by
      dsimp [Bpos]
      exact measurableSet_shiftedPositiveSimplex
        ({i : Fin 5 // i ∉ S}) simplexShrunkMargin (1 - simplexShrunkMargin)
    -- `B` is the preimage of the positive shifted simplex under coordinatewise
    -- negation.
    simpa [B, Bpos] using
      (hBpos.preimage
        (show Measurable fun y : {i : Fin 5 // i ∉ S} → ℝ => -y from measurable_neg))
  have hmargin_nonneg : 0 ≤ simplexShrunkMargin := by
    norm_num [simplexShrunkMargin]
  have hA_threshold :
      (Fintype.card ({i : Fin 5 // i ∈ S}) : ℝ) * simplexShrunkMargin ≤
        1 - simplexShrunkMargin := by
    -- at most five positive-block coordinates can contribute to the shifted
    -- simplex threshold.
    rw [card_subtype_mem_eq_card]
    have hcard : (S.card : ℝ) ≤ 5 := by
      exact_mod_cast Finset.card_le_univ S
    norm_num [simplexShrunkMargin] at ⊢
    linarith
  have hB_threshold :
      (Fintype.card ({i : Fin 5 // i ∉ S}) : ℝ) * simplexShrunkMargin ≤
        1 - simplexShrunkMargin := by
    -- the complementary block has cardinality `5 - S.card`, so the same numerical
    -- bound applies.
    rw [card_subtype_notMem_eq_card_compl]
    have hcard : ((5 - S.card : ℕ) : ℝ) ≤ 5 := by
      exact_mod_cast Nat.sub_le 5 S.card
    norm_num [simplexShrunkMargin] at ⊢
    linarith
  have hmap_apply :
      volume.map e (A ×ˢ B) = volume (A ×ˢ B) := by
    change
      volume.map
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin 5 ↦ ℝ) (fun i ↦ i ∈ S))
          (A ×ˢ B) = volume (A ×ˢ B)
    rw [(MeasureTheory.volume_preserving_piEquivPiSubtypeProd
      (fun _ : Fin 5 ↦ ℝ) (fun i ↦ i ∈ S)).map_eq]
    have hvol :
        @volume ((↥S → ℝ) × ({ i : Fin 5 // i ∉ S } → ℝ))
            (@Measure.prod.measureSpace (↥S → ℝ) ({ i : Fin 5 // i ∉ S } → ℝ)
              (@MeasureSpace.pi (↥S)
                (Subtype.fintype (fun i : Fin 5 ↦ i ∈ S))
                (fun _ ↦ ℝ) (fun _ ↦ Real.measureSpace))
              MeasureSpace.pi) =
          @volume ((↥S → ℝ) × ({ i : Fin 5 // i ∉ S } → ℝ))
            (@Measure.prod.measureSpace (↥S → ℝ) ({ i : Fin 5 // i ∉ S } → ℝ)
              (@MeasureSpace.pi (↥S)
                (Finset.Subtype.fintype S)
                (fun _ ↦ ℝ) (fun _ ↦ Real.measureSpace))
              MeasureSpace.pi) :=
      splitProductVolumeEqFinsetSubtypeVolume S
    exact congrArg (fun μ : Measure ((↥S → ℝ) × ({ i : Fin 5 // i ∉ S } → ℝ)) ↦ μ (A ×ˢ B)) hvol
  have hA_volume :
      volume.real A =
        (1 - ((S.card : ℝ) + 1) * simplexShrunkMargin) ^ S.card /
          (Nat.factorial S.card : ℝ) := by
    -- the shifted-simplex formula on the `S`-subtype gives the positive-block
    -- factor after rewriting its cardinality as `S.card`.
    calc
      volume.real A =
          (1 - simplexShrunkMargin -
              (Fintype.card ({i : Fin 5 // i ∈ S}) : ℝ) * simplexShrunkMargin) ^
              Fintype.card ({i : Fin 5 // i ∈ S}) /
            (Nat.factorial (Fintype.card ({i : Fin 5 // i ∈ S})) : ℝ) := by
              simpa [A] using
                (volumeReal_shiftedPositiveSimplex
                  ({i : Fin 5 // i ∈ S}) simplexShrunkMargin (1 - simplexShrunkMargin)
                  hmargin_nonneg hA_threshold)
      _ =
          (1 - ((S.card : ℝ) + 1) * simplexShrunkMargin) ^ S.card /
            (Nat.factorial S.card : ℝ) := by
              rw [card_subtype_mem_eq_card]
              congr 2
              ring_nf
  have hB_volume :
      volume.real B =
        (1 - (((5 - S.card : ℕ) : ℝ) + 1) * simplexShrunkMargin) ^ (5 - S.card) /
          (Nat.factorial (5 - S.card) : ℝ) := by
    -- negate the complementary block once, then apply the same shifted-simplex
    -- volume theorem on the complement subtype.
    calc
      volume.real B =
          volume.real
            {y : {i : Fin 5 // i ∉ S} → ℝ |
              (∀ i, simplexShrunkMargin ≤ y i) ∧ ∑ i, y i ≤ 1 - simplexShrunkMargin} := by
                simpa [B] using
                  (volumeReal_negShiftedPositiveSimplex
                    ({i : Fin 5 // i ∉ S}) simplexShrunkMargin (1 - simplexShrunkMargin))
      _ =
          (1 - simplexShrunkMargin -
              (Fintype.card ({i : Fin 5 // i ∉ S}) : ℝ) * simplexShrunkMargin) ^
              Fintype.card ({i : Fin 5 // i ∉ S}) /
            (Nat.factorial (Fintype.card ({i : Fin 5 // i ∉ S})) : ℝ) := by
              exact volumeReal_shiftedPositiveSimplex
                ({i : Fin 5 // i ∉ S}) simplexShrunkMargin (1 - simplexShrunkMargin)
                hmargin_nonneg hB_threshold
      _ =
          (1 - (((5 - S.card : ℕ) : ℝ) + 1) * simplexShrunkMargin) ^ (5 - S.card) /
            (Nat.factorial (5 - S.card) : ℝ) := by
              rw [card_subtype_notMem_eq_card_compl]
              congr 2
              ring_nf
  -- transport volume through the split equivalence once, then multiply the two
  -- block volumes.
  calc
    volume.real (simplexShrunkSignCell S) = volume.real (e ⁻¹' (A ×ˢ B)) := by
      rw [hpreimage]
    _ = (volume.map e).real (A ×ˢ B) := by
          rw [MeasureTheory.map_measureReal_apply e.measurable (hA_meas.prod hB_meas)]
    _ = volume.real (A ×ˢ B) := by
          rw [Measure.real_def, Measure.real_def, hmap_apply]
    _ = volume.real A * volume.real B := by
          rw [MeasureTheory.Measure.volume_eq_prod]
          simpa using (MeasureTheory.measureReal_prod_prod (μ := volume) (ν := volume) A B)
    _ =
        ((1 - ((S.card : ℝ) + 1) * simplexShrunkMargin) ^ S.card /
            (Nat.factorial S.card : ℝ)) *
          ((1 - (((5 - S.card : ℕ) : ℝ) + 1) * simplexShrunkMargin) ^ (5 - S.card) /
            (Nat.factorial (5 - S.card) : ℝ)) := by
          rw [hA_volume, hB_volume]

/-- Regroup the sign-cell volume sum by the cardinality of the sign
set. -/
private lemma simplexShrunkSignCellVolume_sumByCard :
    ∑ S ∈ (Finset.univ.powerset : Finset (Finset (Fin 5))),
        volume.real (simplexShrunkSignCell S) =
      ∑ k ∈ Finset.range 6,
        (Nat.choose 5 k : ℝ) *
          (((1 - ((k : ℝ) + 1) * simplexShrunkMargin) ^ k / (Nat.factorial k : ℝ)) *
            ((1 - (((5 - k : ℕ) : ℝ) + 1) * simplexShrunkMargin) ^ (5 - k) /
              (Nat.factorial (5 - k) : ℝ))) := by
  let f : ℕ → ℝ := fun k ↦
    ((1 - ((k : ℝ) + 1) * simplexShrunkMargin) ^ k / (Nat.factorial k : ℝ)) *
      ((1 - (((5 - k : ℕ) : ℝ) + 1) * simplexShrunkMargin) ^ (5 - k) /
        (Nat.factorial (5 - k) : ℝ))
  -- the explicit cell formula depends only on `S.card`, so the powerset sum
  -- collapses to the standard binomial count of subsets of each size.
  calc
    ∑ S ∈ (Finset.univ.powerset : Finset (Finset (Fin 5))),
        volume.real (simplexShrunkSignCell S) =
      ∑ S ∈ (Finset.univ.powerset : Finset (Finset (Fin 5))), f S.card := by
        refine Finset.sum_congr rfl ?_
        intro T hT
        simpa [f] using (volumeReal_simplexShrunkSignCell T)
    _ =
      ∑ k ∈ Finset.range 6, (Nat.choose 5 k : ℝ) * f k := by
        simpa [f, Finset.card_univ, nsmul_eq_mul] using
          (Finset.sum_powerset_apply_card (α := ℝ) (β := Fin 5) f
            (x := (Finset.univ : Finset (Fin 5))))

/-- The simplex translate union has real volume larger than the
selection threshold needed to beat the one-member upper bound. -/
private lemma simplexTranslateFamilyUnionLowerBound :
    (1 / 120 : ℝ) <
      ((1 - (1 / 30 : ℝ)) / (3 : ℝ) ^ 5) * volume.real (⋃₀ simplexTranslateFamily) := by
  let s : Finset (Finset (Fin 5)) := Finset.univ.powerset
  have hs_disj : PairwiseDisjoint (↑s) simplexShrunkSignCell := by
    simpa [s] using simplexShrunkSignCell_pairwiseDisjoint
  have hs_subset : (⋃ T ∈ s, simplexShrunkSignCell T) ⊆ ⋃₀ simplexTranslateFamily := by
    -- every sign cell already sits in the translate union, so the finite cell
    -- union is a measurable lower bound for the whole family union.
    intro z hz
    simp only [Set.mem_iUnion] at hz
    rcases hz with ⟨T, hT, hzT⟩
    exact simplexShrunkSignCell_subset_sUnion_family T hzT
  have hs_fin :
      ∀ T ∈ s, volume (simplexShrunkSignCell T) ≠ ⊤ := by
    -- each cell is contained in the finite-measure family union.
    intro T hT
    exact ne_top_of_le_ne_top simplexTranslateFamilySpec.2.ne
      (measure_mono (simplexShrunkSignCell_subset_sUnion_family T))
  have hs_union :
      volume.real (⋃ T ∈ s, simplexShrunkSignCell T) =
        ∑ T ∈ s, volume.real (simplexShrunkSignCell T) := by
    -- the 32 sign cells are pairwise disjoint and measurable, so finite additivity
    -- turns their union volume into a finite sum.
    exact MeasureTheory.measureReal_biUnion_finset (μ := volume) hs_disj
      (fun T hT ↦ simplexShrunkSignCell_measurableSet T) hs_fin
  have hs_sum_le :
      ∑ T ∈ s, volume.real (simplexShrunkSignCell T) ≤ volume.real (⋃₀ simplexTranslateFamily) := by
    rw [← hs_union]
    exact measureReal_mono hs_subset simplexTranslateFamilySpec.2.ne
  have hfactor_nonneg : 0 ≤ ((1 - (1 / 30 : ℝ)) / (3 : ℝ) ^ 5) := by
    positivity
  have hs_numeric :
      (1 / 120 : ℝ) <
        ((1 - (1 / 30 : ℝ)) / (3 : ℝ) ^ 5) *
          (∑ T ∈ s, volume.real (simplexShrunkSignCell T)) := by
    -- after grouping by subset cardinality, the remaining inequality is a finite
    -- rational computation in dimension five.
    rw [simplexShrunkSignCellVolume_sumByCard]
    have hvalue :
        ((1 - (1 / 30 : ℝ)) / (3 : ℝ) ^ 5) *
            ∑ x ∈ Finset.range 6,
              (Nat.choose 5 x : ℝ) *
                (((1 - ((x : ℝ) + 1) * simplexShrunkMargin) ^ x /
                      (Nat.factorial x : ℝ)) *
                  ((1 - (((5 - x : ℕ) : ℝ) + 1) * simplexShrunkMargin) ^ (5 - x) /
                    (Nat.factorial (5 - x) : ℝ))) =
          (60785053682062220274641 : ℝ) / 7290000000000000000000000 := by
      have hchoose2 : Nat.choose 5 2 = 10 := by decide
      have hchoose3 : Nat.choose 5 3 = 10 := by decide
      norm_num [s, simplexShrunkMargin, Finset.sum_range_succ]
      rw [hchoose2, hchoose3]
      norm_num
    rw [hvalue]
    norm_num
  calc
    (1 / 120 : ℝ) <
        ((1 - (1 / 30 : ℝ)) / (3 : ℝ) ^ 5) *
          (∑ T ∈ s, volume.real (simplexShrunkSignCell T)) := hs_numeric
    _ ≤ ((1 - (1 / 30 : ℝ)) / (3 : ℝ) ^ 5) * volume.real (⋃₀ simplexTranslateFamily) := by
          gcongr

/-- Translates of an asymmetric open simplex in dimension five have finite union volume
and fail the large disjoint selection bound. -/
theorem exists_simplex_family_without_large_selection :
    ∃ (C : Set (Fin 5 → ℝ)) (𝒰 : Set (Set (Fin 5 → ℝ))),
      IsAsymmetricCommonHomotheticModel C 𝒰 ∧
      HasFiniteUnionMeasure 𝒰 ∧
      ¬ HasLargeMeasureSelection 𝒰 := by
  refine ⟨standardOpenSimplexFive, simplexTranslateFamily, simplexTranslateFamilySpec.1,
    simplexTranslateFamilySpec.2, ?_⟩
  intro hlarge
  rcases hlarge (1 / 30 : ℝ) (by norm_num) with ⟨s, hs_subset, hs_disj, hs_large⟩
  have hs_pairwise : (↑s : Set (Set (Fin 5 → ℝ))).PairwiseDisjoint id := by
    intro U hU V hV hUV
    exact hs_disj hU hV hUV
  have hs_upper :
      s.sum (fun U ↦ volume.real U) ≤ (1 / 120 : ℝ) :=
    simplexTranslateFamilySelectionBound s hs_subset hs_pairwise
  have hthreshold :
      (1 / 120 : ℝ) <
        ((1 - (1 / 30 : ℝ)) / (3 : ℝ) ^ 5) * volume.real (⋃₀ simplexTranslateFamily) :=
    simplexTranslateFamilyUnionLowerBound
  have hs_lower : (1 / 120 : ℝ) < s.sum (fun U ↦ volume.real U) :=
    lt_trans hthreshold hs_large
  exact (not_lt_of_ge hs_upper) hs_lower

end MeasureTheory.Homothetic

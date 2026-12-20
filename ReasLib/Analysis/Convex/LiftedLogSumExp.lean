/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Barrier
public import ReasLib.Analysis.Convex.ExponentialCone
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The lifted log-sum-exp barrier

The lifted domain consists of coordinatewise exponential-cone constraints on
`(x i - t, y i, τ)` with the normalization `∑ i, y i = τ`. The interior of its
closure in the normalization hyperplane is characterized by strict coordinate
inequalities. Summing the scalar logarithmic barriers gives a continuous barrier
on that interior which tends to infinity along sequences approaching the frontier.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Section 5.4.7.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace LiftedLogSumExp

universe v

/-- An ambient lifted point contains two coordinate vectors, an offset, and a scale. -/
abbrev Point (ι : Type v) := EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × ℝ × ℝ

variable {ι : Type v} [Fintype ι]

/-- The lifted cone `hat Q` consists of the quadruples `(x, y, t, τ)` such
that each coordinate triple `((x^(i) - t, y^(i)), τ)` lies in `ExponentialCone.domain` and
`∑ i, y^(i) = τ`. -/
@[expose] def domain : Set (Point ι)
  | (x, y, t, τ) =>
      (∀ i : ι, ((x i - t, y i), τ) ∈ ExponentialCone.domain) ∧
        ∑ i : ι, y i = τ

/-- A quadruple `(x, y, t, τ)` belongs to `domain` exactly when each coordinate
triple `((x^(i) - t, y^(i)), τ)` lies in `ExponentialCone.domain` and `∑ i, y^(i) = τ`. -/
theorem mem_domain_iff
    {x y : EuclideanSpace ℝ ι} {t τ : ℝ} :
    (x, y, t, τ) ∈ domain ↔
      (∀ i : ι, ((x i - t, y i), τ) ∈ ExponentialCone.domain) ∧
        ∑ i : ι, y i = τ :=
  Iff.rfl

/-- The ambient logarithmic barrier `Ψ_L(x, y, t, τ)` is the finite sum of the canonical scalar
exponential-cone barriers on the coordinate triples `((x^(i) - t, y^(i)), τ)`. -/
@[expose] def barrier : Point ι → ℝ :=
  fun p ↦ ∑ i : ι, ExponentialCone.barrier ((p.1 i - p.2.2.1, p.2.1 i), p.2.2.2)

-- Proof sketch: unfold `barrier`; evaluating at `(x, y, t, τ)` is a direct
-- substitution into the coordinatewise scalar barrier sum.
/-- Evaluating `barrier` at `(x, y, t, τ)` gives the finite sum of the scalar
exponential-cone barriers on the coordinates `((x^(i) - t, y^(i)), τ)`. -/
@[simp]
theorem barrier_apply
    (x y : EuclideanSpace ℝ ι) (t τ : ℝ) :
    barrier (x, y, t, τ) =
      ∑ i : ι, ExponentialCone.barrier ((x i - t, y i), τ) :=
  rfl

-- Proof sketch: rewrite each summand with `ExponentialCone.barrier_apply`, use positivity to
-- expand `log (y^(i) / τ) = log y^(i) - log τ`, and then rearrange the logarithmic slack term.
/-- On the positive branch `τ > 0` and `y^(i) > 0`, the lifted barrier expands to the logarithmic
formula for `Ψ_L(x, y, t, τ)`. -/
theorem barrier_apply_formula
    (x y : EuclideanSpace ℝ ι) (t τ : ℝ) (hτ : 0 < τ) (hy : ∀ i : ι, 0 < y i) :
    barrier (x, y, t, τ) =
      -∑ i : ι,
        (Real.log (t + τ * Real.log (y i) - x i - τ * Real.log τ) +
          Real.log (y i) + Real.log τ) := by
  rw [barrier, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [ExponentialCone.barrier_apply]
  have harg :
      τ * Real.log (y i / τ) - (x i - t) =
        t + τ * Real.log (y i) - x i - τ * Real.log τ := by
    rw [Real.log_div (hy i).ne' hτ.ne']
    ring
  rw [harg]
  ring

/-- The linear normalization functional whose kernel cuts out the hyperplane `∑ i, y i = τ`. -/
private def normalizationLinearMap : Point ι →ₗ[ℝ] ℝ where
  toFun := fun p ↦ (∑ i : ι, p.2.1 i) - p.2.2.2
  map_add' p q := by
    simp [Finset.sum_add_distrib, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  map_smul' c p := by
    simp only [Prod.smul_snd, Prod.smul_fst, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
      sub_eq_add_neg]
    rw [← Finset.mul_sum]
    ring_nf

/-- The normalization hyperplane `∑ i, y i = τ` on which the relative geometry of `hat Q` is
considered. -/
def normalization : AffineSubspace ℝ (Point ι) :=
  Submodule.toAffineSubspace (LinearMap.ker (normalizationLinearMap (ι := ι)))

/-- The `i`-th scalar exponential-cone coordinate extracted from a
point of the normalization hyperplane. -/
@[expose] def coordinate (i : ι) : normalization (ι := ι) → ((ℝ × ℝ) × ℝ) :=
  fun p ↦ ((p.1.1 i - p.1.2.2.1, p.1.2.1 i), p.1.2.2.2)

-- Proof sketch: the coordinate map just reads off the `i`-th entries of `x` and `y` together
-- with the shared slack variables `(t, τ)` from the underlying quadruple.
/-- Evaluating the `i`-th coordinate map on `(x, y, t, τ)` returns `((x^(i) - t, y^(i)), τ)`. -/
@[simp]
theorem coordinate_apply
    (i : ι) (x y : EuclideanSpace ℝ ι) (t τ : ℝ)
    (hxy : (x, y, t, τ) ∈ normalization) :
    coordinate i ⟨(x, y, t, τ), hxy⟩ = ((x i - t, y i), τ) :=
  rfl

-- Proof sketch: every component of the coordinate map is built from continuous projections and
-- arithmetic on the ambient product space, so the resulting map is continuous on the normalization hyperplane.
/-- The ambient `i`-th coordinate extraction map on the ambient product is
continuous. -/
theorem continuous_coordinateAmbient (i : ι) :
    Continuous (fun p : Point ι ↦ ((p.1 i - p.2.2.1, p.2.1 i), p.2.2.2)) := by
  have hx : Continuous (fun p : Point ι ↦ p.1 i) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : ι ↦ ℝ) i).comp continuous_fst
  have hy : Continuous (fun p : Point ι ↦ p.2.1 i) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : ι ↦ ℝ) i).comp
        (continuous_fst.comp continuous_snd)
  have ht : Continuous (fun p : Point ι ↦ p.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hτ : Continuous (fun p : Point ι ↦ p.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  exact ((hx.sub ht).prodMk hy).prodMk hτ

/-- Each scalar coordinate map on the normalization hyperplane is
continuous. -/
theorem continuous_coordinate (i : ι) :
    Continuous (coordinate (ι := ι) i) :=
  (continuous_coordinateAmbient (ι := ι) i).comp continuous_subtype_val

-- Proof sketch: unfold `normalization`; the defining equation is
-- exactly the displayed normalization identity.
/-- A quadruple `(x, y, t, τ)` belongs to the normalization hyperplane exactly when
`∑ i, y i = τ`. -/
theorem mem_normalization_iff
    {x y : EuclideanSpace ℝ ι} {t τ : ℝ} :
    (x, y, t, τ) ∈ normalization ↔ ∑ i, y i = τ := by
  simp [normalization,
    normalizationLinearMap, sub_eq_zero]

/-- The relative-domain model of `hat Q`, viewed on the carrier of the normalization affine
hyperplane, is the pullback of the ambient lifted cone along the hyperplane inclusion. -/
abbrev relativeDomain : Set (normalization (ι := ι)) :=
  Subtype.val ⁻¹' domain

/-- A point of the normalization affine subspace belongs to `relativeDomain`
exactly when its underlying quadruple belongs to the lifted cone `domain`. -/
theorem mem_relativeDomain_iff
    (p : normalization (ι := ι)) :
    p ∈ relativeDomain ↔ p.1 ∈ domain :=
  Iff.rfl

-- Proof sketch: on the normalization hyperplane, the only nontrivial lifted-cone conditions are
-- the coordinatewise exponential-cone memberships, because the normalization equation is already
-- built into the subtype.
/-- On the normalization hyperplane, belonging to the lifted relative
domain is equivalent to the coordinatewise scalar exponential-cone conditions. -/
theorem mem_relativeDomain_iff_forall_coordinate
    (p : normalization (ι := ι)) :
    p ∈ relativeDomain ↔
      ∀ i : ι, coordinate (ι := ι) i p ∈ ExponentialCone.domain := by
  rcases p with ⟨⟨x, y, t, τ⟩, hp⟩
  rw [mem_relativeDomain_iff, mem_domain_iff]
  have hnorm : ∑ i : ι, y i = τ := by
    exact (mem_normalization_iff).1 hp
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, hnorm⟩

/-- The restriction of `Ψ_L` to the normalization hyperplane `∑ i, y i = τ`. -/
abbrev hyperplaneBarrier : normalization (ι := ι) → ℝ :=
  barrier ∘ Subtype.val

-- Proof sketch: unfold `hyperplaneBarrier`; it is defined by evaluating the
-- ambient barrier `barrier` on the underlying quadruple.
/-- Evaluating the restricted barrier on the normalization hyperplane agrees with the ambient
formula `barrier`. -/
theorem hyperplaneBarrier_apply
    (p : normalization (ι := ι)) :
    hyperplaneBarrier p = barrier p.1 :=
  rfl

-- Proof sketch: the restricted hyperplane barrier is still the finite sum of the scalar
-- exponential-cone barriers evaluated on the extracted coordinate triples.
/-- Evaluating the hyperplane-restricted barrier is the sum of the scalar barriers on the
coordinate maps. -/
theorem hyperplaneBarrier_eq_sum_coordinates
    (p : normalization (ι := ι)) :
    hyperplaneBarrier p =
      ∑ i : ι, ExponentialCone.barrier (coordinate (ι := ι) i p) := by
  rcases p with ⟨⟨x, y, t, τ⟩, hp⟩
  change barrier (x, y, t, τ) =
    ∑ i : ι, ExponentialCone.barrier ((x i - t, y i), τ)
  rw [barrier_apply]

/-- The strict coordinatewise exponential-cone slice inside the
normalization hyperplane. This is the verified open prefix of the intended intrinsic relative
interior description. -/
@[expose] def strictDomain : Set (normalization (ι := ι)) :=
  ⋂ i : ι,
    {p : normalization (ι := ι) | coordinate (ι := ι) i p ∈ interior ExponentialCone.domain}

-- Proof sketch: each coordinate condition is open, and strict coordinatewise feasibility implies
-- ordinary lifted feasibility. Therefore this strict slice is an open subset of the relative
-- domain, hence of `interior (closure (relativeDomain (ι := ι)))`.
/-- The strict coordinatewise slice is an open subset of
`interior (closure relativeDomain)`. -/
theorem strictDomain_subset_interior_closure :
    strictDomain (ι := ι) ⊆ interior (closure (relativeDomain (ι := ι))) := by
  intro p hp
  have hopen_coord (i : ι) :
      IsOpen {p : normalization (ι := ι) | coordinate (ι := ι) i p ∈ interior ExponentialCone.domain} := by
    exact isOpen_interior.preimage (continuous_coordinate (ι := ι) i)
  have hopen :
      IsOpen (strictDomain (ι := ι)) := by
    classical
    simpa [strictDomain] using
      (isOpen_biInter_finset
        (s := Finset.univ)
        (f := fun i : ι ↦
          {p : normalization (ι := ι) | coordinate (ι := ι) i p ∈ interior ExponentialCone.domain})
        (fun i _ ↦ hopen_coord i))
  have hsubset :
      strictDomain (ι := ι) ⊆ relativeDomain (ι := ι) := by
    intro q hq
    rw [mem_relativeDomain_iff_forall_coordinate]
    intro i
    exact interior_subset (by
      simpa [strictDomain] using
        show q ∈ {p : normalization (ι := ι) | coordinate (ι := ι) i p ∈ interior ExponentialCone.domain}
        from by
          exact mem_iInter.1 hq i)
  exact interior_maximal (show strictDomain (ι := ι) ⊆ closure (relativeDomain (ι := ι)) from
      fun q hq ↦ subset_closure (hsubset hq)) hopen hp

/-- Splitting the finite normalization sum at two distinct indices
isolates the two active coordinates and the untouched remainder. -/
private lemma two_coordinate_sum_split
    [DecidableEq ι] (y : EuclideanSpace ℝ ι) {i j : ι} (hij : i ≠ j) :
    y j + (y i + ((Finset.univ.erase j).erase i).sum (fun k ↦ y k)) =
      ∑ k : ι, y k := by
  classical
  have hi_mem_erase : i ∈ (Finset.univ.erase j : Finset ι) := by
    simp [hij]
  calc
    y j + (y i + ((Finset.univ.erase j).erase i).sum (fun k ↦ y k))
        = y j + (Finset.univ.erase j).sum (fun k ↦ y k) := by
            rw [Finset.add_sum_erase (Finset.univ.erase j) (fun k => y k) hi_mem_erase]
    _ = ∑ k : ι, y k := by
          exact Finset.add_sum_erase Finset.univ (fun k => y k) (Finset.mem_univ j)

/-- The ambient point obtained by replacing one coordinate and one
compensating `y`-coordinate while keeping the normalization equation. -/
private def coordinateSectionAmbient
    [DecidableEq ι] (p : normalization (ι := ι)) (i j : ι) (_hij : i ≠ j) :
    ((ℝ × ℝ) × ℝ) → Point ι :=
  fun z ↦
    let x := p.1.1
    let y := p.1.2.1
    let t := p.1.2.2.1
    let rest := ((Finset.univ.erase j).erase i).sum (fun k ↦ y k)
    ( WithLp.toLp 2 (fun k ↦ if k = i then z.1.1 + t else x k)
    , WithLp.toLp 2
        (fun k ↦ if k = i then z.1.2 else if k = j then z.2 - z.1.2 - rest else y k)
    , t
    , z.2 )

/-- The compensating-coordinate ambient section still lies in the
normalization hyperplane. -/
private lemma coordinateSectionAmbient_mem
    [DecidableEq ι] (p : normalization (ι := ι)) (i j : ι) (hij : i ≠ j) (z : ((ℝ × ℝ) × ℝ)) :
    coordinateSectionAmbient (ι := ι) p i j hij z ∈
      normalization := by
  classical
  rcases p with ⟨⟨x, y, t, τ⟩, hp⟩
  have hrest :
      ((Finset.univ.erase j).erase i).sum
          (fun k ↦
            (if k = i then z.1.2
              else if k = j then z.2 - z.1.2 - ((Finset.univ.erase j).erase i).sum (fun l ↦ y l)
              else y k)) =
        ((Finset.univ.erase j).erase i).sum (fun k ↦ y k) := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk_ne_i : k ≠ i := (Finset.mem_erase.mp hk).1
    have hk_ne_j : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [hk_ne_i, hk_ne_j]
  let y' : EuclideanSpace ℝ ι := WithLp.toLp 2 fun k ↦
    if k = i then z.1.2
    else if k = j then z.2 - z.1.2 - ((Finset.univ.erase j).erase i).sum (fun l ↦ y l)
    else y k
  have hsplit :=
    two_coordinate_sum_split (ι := ι) (y := y') hij
  have hsum_y' :
      ((Finset.univ.erase j).erase i).sum (fun k ↦ y' k) =
        ((Finset.univ.erase j).erase i).sum (fun k ↦ y k) := by
    simpa [y'] using hrest
  have hsum :
      ∑ k : ι,
        (if k = i then z.1.2
          else if k = j then z.2 - z.1.2 - ((Finset.univ.erase j).erase i).sum (fun l ↦ y l)
          else y k) = z.2 := by
    have hleft :
        y' j + (y' i + ((Finset.univ.erase j).erase i).sum (fun k ↦ y' k)) = z.2 := by
      rw [hsum_y']
      simp [y', hij, hij.symm]
    exact hsplit.symm.trans hleft
  simpa [coordinateSectionAmbient,
    mem_normalization_iff] using hsum

/-- The compensating-coordinate ambient section is continuous. -/
private lemma continuous_coordinateSectionAmbient
    [DecidableEq ι] (p : normalization (ι := ι)) (i j : ι) (hij : i ≠ j) :
    Continuous (coordinateSectionAmbient (ι := ι) p i j hij) := by
  classical
  rcases p with ⟨⟨x, y, t, τ⟩, hp⟩
  let rest : ℝ := ((Finset.univ.erase j).erase i).sum (fun k ↦ y k)
  have hxFun :
      Continuous fun z : ((ℝ × ℝ) × ℝ) ↦
        (fun k ↦ if k = i then z.1.1 + t else x k) := by
    exact continuous_pi fun k ↦ by
      by_cases hk : k = i
      · subst hk
        simp only
        exact continuous_fst.fst.add
          (continuous_const : Continuous fun _ : ((ℝ × ℝ) × ℝ) ↦ t)
      · simp [hk]
        simpa using (continuous_const : Continuous fun _ : ((ℝ × ℝ) × ℝ) ↦ x k)
  have hx :
      Continuous fun z : ((ℝ × ℝ) × ℝ) ↦
        WithLp.toLp 2 (fun k ↦ if k = i then z.1.1 + t else x k) := by
    exact (EuclideanSpace.equiv ι ℝ).toHomeomorph.symm.continuous.comp hxFun
  have hyFun :
      Continuous fun z : ((ℝ × ℝ) × ℝ) ↦
        (fun k ↦ if k = i then z.1.2 else if k = j then z.2 - z.1.2 - rest else y k) := by
    exact continuous_pi fun k ↦ by
      by_cases hk : k = i
      · subst hk
        simpa using continuous_fst.snd
      · by_cases hk' : k = j
        · subst hk'
          simp only [hij.symm, ite_false, ite_true]
          exact (continuous_snd.sub continuous_fst.snd).sub
            (continuous_const : Continuous fun _ : ((ℝ × ℝ) × ℝ) ↦ rest)
        · simp [hk, hk']
          simpa using (continuous_const : Continuous fun _ : ((ℝ × ℝ) × ℝ) ↦ y k)
  have hy :
      Continuous fun z : ((ℝ × ℝ) × ℝ) ↦
        WithLp.toLp 2
          (fun k ↦ if k = i then z.1.2 else if k = j then z.2 - z.1.2 - rest else y k) := by
    exact (EuclideanSpace.equiv ι ℝ).toHomeomorph.symm.continuous.comp hyFun
  have htail : Continuous fun z : ((ℝ × ℝ) × ℝ) ↦ ((t, z.2) : ℝ × ℝ) := by
    simpa using (continuous_const.prodMk continuous_snd)
  change Continuous
    (fun z : ((ℝ × ℝ) × ℝ) ↦
      ( WithLp.toLp 2 (fun k ↦ if k = i then z.1.1 + t else x k)
      , WithLp.toLp 2
          (fun k ↦ if k = i then z.1.2 else if k = j then z.2 - z.1.2 - rest else y k)
      , t
      , z.2 ))
  simpa using hx.prodMk (hy.prodMk htail)

/-- In the nontrivial index case, each coordinate projection on the
normalization hyperplane admits a continuous global section obtained by adjusting one compensating
`y`-coordinate to preserve `∑ y = τ`. -/
private lemma coordinate_has_global_section
    [Nontrivial ι] (p : normalization (ι := ι)) (i : ι) :
    ∃ s : ((ℝ × ℝ) × ℝ) → (normalization (ι := ι)),
      Continuous s ∧
      s (coordinate (ι := ι) i p) = p ∧
      ∀ z : ((ℝ × ℝ) × ℝ),
        coordinate (ι := ι) i (s z) = z := by
  classical
  obtain ⟨j, hij⟩ := exists_ne i
  have hij' : i ≠ j := hij.symm
  let s : ((ℝ × ℝ) × ℝ) → (normalization (ι := ι)) := fun z ↦
    ⟨coordinateSectionAmbient (ι := ι) p i j hij' z,
      coordinateSectionAmbient_mem (ι := ι) p i j hij' z⟩
  refine ⟨s, ?_, ?_, ?_⟩
  · -- The section is continuous because the ambient replacement map is coordinatewise continuous.
    have hs :
        Continuous (coordinateSectionAmbient (ι := ι) p i j hij') :=
      continuous_coordinateSectionAmbient (ι := ι) p i j hij'
    simpa [s] using Continuous.subtype_mk hs
      (coordinateSectionAmbient_mem (ι := ι) p i j hij')
  · -- Evaluating the section at the original coordinate reconstructs the original point.
    rcases p with ⟨⟨x, y, t, τ⟩, hp⟩
    have hnorm : ∑ k : ι, y k = τ :=
      (mem_normalization_iff).1 hp
    have hsplit :=
      two_coordinate_sum_split (ι := ι) (y := y) hij'
    have hyj :
        τ - y i - ((Finset.univ.erase j).erase i).sum (fun k ↦ y k) = y j := by
      have hsum' : y j + (y i + ((Finset.univ.erase j).erase i).sum (fun k ↦ y k)) = τ := by
        simpa [hnorm] using hsplit
      linarith
    ext k
    · by_cases hk : k = i
      · subst hk
        simp [s, coordinateSectionAmbient]
      · simp [s, coordinateSectionAmbient, hk]
    · by_cases hk : k = i
      · subst hk
        simp [s, coordinateSectionAmbient]
      · by_cases hk' : k = j
        · subst hk'
          simp [s, coordinateSectionAmbient, hij, hyj]
        · simp [s, coordinateSectionAmbient, hk, hk']
    · simp [s, coordinateSectionAmbient]
    · simp [s, coordinateSectionAmbient]
  · -- The chosen coordinate is read back exactly, by construction of the section.
    intro z
    simp [s, coordinateSectionAmbient, hij']

/-- Every point of `closure (relativeDomain (ι := ι))` has each scalar coordinate in
`closure ExponentialCone.domain`. -/
private lemma coordinate_mem_closure_of_mem_closure
    {p : normalization (ι := ι)} (hp : p ∈ closure (relativeDomain (ι := ι))) (i : ι) :
    coordinate (ι := ι) i p ∈ closure ExponentialCone.domain := by
  have hsubset :
      (relativeDomain (ι := ι)) ⊆ coordinate (ι := ι) i ⁻¹' closure ExponentialCone.domain := by
    intro q hq
    rw [mem_preimage]
    exact subset_closure <|
      (mem_relativeDomain_iff_forall_coordinate (ι := ι) q).1 hq i
  have hclosed :
      IsClosed (coordinate (ι := ι) i ⁻¹' closure ExponentialCone.domain) :=
    isClosed_closure.preimage (continuous_coordinate (ι := ι) i)
  exact (closure_minimal hsubset hclosed hp)

/-- Every point of the intrinsic interior of the closed normalized
lifted cone has each scalar coordinate in `interior (closure ExponentialCone.domain)`. -/
private lemma coordinate_mem_interior_closure_of_mem_interior_closure
    {p : normalization (ι := ι)} (hp : p ∈ interior (closure (relativeDomain (ι := ι)))) (i : ι) :
    coordinate (ι := ι) i p ∈ interior (closure ExponentialCone.domain) := by
  classical
  by_cases hsub : Subsingleton ι
  · let z0 := coordinate (ι := ι) i p
    have hz0_closure : z0 ∈ closure ExponentialCone.domain :=
      coordinate_mem_closure_of_mem_closure (ι := ι) (interior_subset hp) i
    rcases p with ⟨⟨x, y, t, τ⟩, hpH⟩
    have hsum : ∑ k : ι, y k = τ :=
      (mem_normalization_iff).1 hpH
    have huniv : (Finset.univ : Finset ι) = {i} := by
      ext k
      simp [hsub.elim k i]
    have hy_eq : y i = τ := by
      simpa [huniv] using hsum
    have hτ_nonneg_on_D : (relativeDomain (ι := ι)) ⊆ {q : normalization (ι := ι) | 0 ≤ q.1.2.2.2} := by
      intro q hq
      have hmem :
          coordinate (ι := ι) i q ∈ ExponentialCone.domain :=
        (mem_relativeDomain_iff_forall_coordinate (ι := ι) q).1 hq i
      exact le_of_lt ((ExponentialCone.mem_domain_iff _ _ _).1 hmem).2
    have hτ_nonneg_set :
        closure (relativeDomain (ι := ι)) ⊆ {q : normalization (ι := ι) | 0 ≤ q.1.2.2.2} := by
      have hclosed : IsClosed {q : normalization (ι := ι) | 0 ≤ q.1.2.2.2} := by
        exact (isClosed_Ici : IsClosed (Set.Ici (0 : ℝ))).preimage
          (show Continuous fun q : normalization (ι := ι) ↦ q.1.2.2.2 from
            continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
      exact closure_minimal hτ_nonneg_on_D hclosed
    have hτ_mem : τ ∈ interior (Set.Ici (0 : ℝ)) := by
      let τSectionAmbient : ℝ → (Point ι) := fun c ↦
        (WithLp.toLp 2 fun k ↦ x k, WithLp.toLp 2 fun _ ↦ c, t, c)
      have hτSection_mem :
          ∀ c : ℝ, τSectionAmbient c ∈ normalization := by
        intro c
        simp [τSectionAmbient, mem_normalization_iff, huniv]
      let τSection : ℝ → (normalization (ι := ι)) := fun c ↦ ⟨τSectionAmbient c, hτSection_mem c⟩
      have hτSectionAmbient_cont : Continuous τSectionAmbient := by
        have hxcont : Continuous fun c : ℝ ↦ WithLp.toLp 2 fun k ↦ x k := by
          exact (EuclideanSpace.equiv ι ℝ).toHomeomorph.symm.continuous.comp continuous_const
        have hyFun : Continuous fun c : ℝ ↦ (fun _ : ι ↦ c) := by
          exact continuous_pi fun k ↦ by
            exact continuous_id
        have hycont : Continuous fun c : ℝ ↦ WithLp.toLp 2 fun _ : ι ↦ c := by
          exact (EuclideanSpace.equiv ι ℝ).toHomeomorph.symm.continuous.comp hyFun
        simpa [τSectionAmbient] using
          hxcont.prodMk (hycont.prodMk (continuous_const.prodMk continuous_id))
      have hτSection_cont : Continuous τSection := by
        simpa [τSection] using Continuous.subtype_mk hτSectionAmbient_cont hτSection_mem
      have hτSection_eq : τSection τ = (⟨(x, y, t, τ), hpH⟩ : normalization (ι := ι)) := by
        ext k
        · simp [τSection, τSectionAmbient]
        · have hk : k = i := hsub.elim k i
          subst hk
          simp [τSection, τSectionAmbient, hy_eq]
        · simp [τSection, τSectionAmbient]
        · simp [τSection, τSectionAmbient]
      rw [mem_interior_iff_mem_nhds]
      have hpnhds : closure (relativeDomain (ι := ι)) ∈ 𝓝 (⟨(x, y, t, τ), hpH⟩ : normalization (ι := ι)) :=
        (mem_interior_iff_mem_nhds).1 hp
      have hpre :
          τSection ⁻¹' closure (relativeDomain (ι := ι)) ∈ 𝓝 τ := by
        have hbase : closure (relativeDomain (ι := ι)) ∈ 𝓝 (τSection τ) := by
          simpa [hτSection_eq] using hpnhds
        exact hτSection_cont.continuousAt.preimage_mem_nhds hbase
      refine mem_of_superset hpre ?_
      intro c hc
      simpa [τSection, τSectionAmbient] using hτ_nonneg_set hc
    have hτ : 0 < τ := by
      simpa [interior_Ici] using hτ_mem
    have hdiff_nonpos_on_D : (relativeDomain (ι := ι)) ⊆ {q : normalization (ι := ι) | q.1.1 i - q.1.2.2.1 ≤ 0} := by
      intro q hq
      have hmem :
          coordinate (ι := ι) i q ∈ ExponentialCone.domain :=
        (mem_relativeDomain_iff_forall_coordinate (ι := ι) q).1 hq i
      have hτq : 0 < q.1.2.2.2 := ((ExponentialCone.mem_domain_iff _ _ _).1 hmem).2
      have hyq_eq : q.1.2.1 i = q.1.2.2.2 := by
        have hsumq :
            ∑ k : ι, q.1.2.1 k = q.1.2.2.2 :=
          (mem_normalization_iff).1 q.2
        simpa [huniv] using hsumq
      have hineq :
          q.1.2.1 i ≥ q.1.2.2.2 * Real.exp ((q.1.1 i - q.1.2.2.1) / q.1.2.2.2) :=
        ((ExponentialCone.mem_domain_iff _ _ _).1 hmem).1
      rw [hyq_eq] at hineq
      have hexp_le_one :
          Real.exp ((q.1.1 i - q.1.2.2.1) / q.1.2.2.2) ≤ 1 := by
        have hineq' :
            q.1.2.2.2 * Real.exp ((q.1.1 i - q.1.2.2.1) / q.1.2.2.2) ≤ q.1.2.2.2 := by
          simpa using hineq
        have hdiv :
            Real.exp ((q.1.1 i - q.1.2.2.1) / q.1.2.2.2) ≤ q.1.2.2.2 / q.1.2.2.2 := by
          exact (le_div_iff₀ hτq).2 <| by simpa [mul_comm] using hineq'
        simpa [hτq.ne'] using hdiv
      have hdiv_le_zero :
          (q.1.1 i - q.1.2.2.1) / q.1.2.2.2 ≤ 0 :=
        (Real.exp_le_one_iff).1 hexp_le_one
      have hnum :
          q.1.1 i - q.1.2.2.1 ≤ 0 := by
        have := (div_le_iff₀ hτq).1 hdiv_le_zero
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
      exact hnum
    have hdiff_nonpos_set :
        closure (relativeDomain (ι := ι)) ⊆ {q : normalization (ι := ι) | q.1.1 i - q.1.2.2.1 ≤ 0} := by
      exact closure_minimal hdiff_nonpos_on_D <|
        (isClosed_Iic : IsClosed (Set.Iic (0 : ℝ))).preimage <|
          ((PiLp.continuous_apply (p := 2) (β := fun _ : ι ↦ ℝ) i).comp
              (continuous_fst.comp continuous_subtype_val)).sub
            (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
    have hdiff_mem : x i - t ∈ interior (Set.Iic (0 : ℝ)) := by
      let diffSectionAmbient : ℝ → (Point ι) := fun a ↦
        (WithLp.toLp 2 fun _ ↦ a + t, WithLp.toLp 2 fun _ ↦ τ, t, τ)
      have hdiffSection_mem :
          ∀ a : ℝ, diffSectionAmbient a ∈ normalization := by
        intro a
        simp [diffSectionAmbient, mem_normalization_iff, huniv]
      let diffSection : ℝ → (normalization (ι := ι)) := fun a ↦ ⟨diffSectionAmbient a, hdiffSection_mem a⟩
      have hdiffSectionAmbient_cont : Continuous diffSectionAmbient := by
        have hxFun : Continuous fun a : ℝ ↦ (fun _ : ι ↦ a + t) := by
          exact continuous_pi fun k ↦ by
            exact continuous_id.add continuous_const
        have hxcont : Continuous fun a : ℝ ↦ WithLp.toLp 2 fun _ : ι ↦ a + t := by
          exact (EuclideanSpace.equiv ι ℝ).toHomeomorph.symm.continuous.comp hxFun
        have hyFun : Continuous fun _ : ℝ ↦ (fun _ : ι ↦ τ) := by
          exact continuous_pi fun k ↦ by
            simpa using (continuous_const : Continuous fun _ : ℝ ↦ τ)
        have hycont : Continuous fun a : ℝ ↦ WithLp.toLp 2 fun _ : ι ↦ τ := by
          exact (EuclideanSpace.equiv ι ℝ).toHomeomorph.symm.continuous.comp hyFun
        simpa [diffSectionAmbient] using
          hxcont.prodMk (hycont.prodMk (continuous_const.prodMk continuous_const))
      have hdiffSection_cont : Continuous diffSection := by
        simpa [diffSection] using Continuous.subtype_mk hdiffSectionAmbient_cont hdiffSection_mem
      have hdiffSection_eq : diffSection (x i - t) = (⟨(x, y, t, τ), hpH⟩ : normalization (ι := ι)) := by
        ext k
        · have hk : k = i := hsub.elim k i
          subst hk
          simp [diffSection, diffSectionAmbient]
        · have hk : k = i := hsub.elim k i
          subst hk
          simp [diffSection, diffSectionAmbient, hy_eq]
        · simp [diffSection, diffSectionAmbient]
        · simp [diffSection, diffSectionAmbient]
      rw [mem_interior_iff_mem_nhds]
      have hpnhds : closure (relativeDomain (ι := ι)) ∈ 𝓝 (⟨(x, y, t, τ), hpH⟩ : normalization (ι := ι)) :=
        (mem_interior_iff_mem_nhds).1 hp
      have hpre :
          diffSection ⁻¹' closure (relativeDomain (ι := ι)) ∈ 𝓝 (x i - t) := by
        have hbase : closure (relativeDomain (ι := ι)) ∈ 𝓝 (diffSection (x i - t)) := by
          simpa [hdiffSection_eq] using hpnhds
        exact hdiffSection_cont.continuousAt.preimage_mem_nhds hbase
      refine mem_of_superset hpre ?_
      intro a ha
      simpa [diffSection, diffSectionAmbient] using hdiff_nonpos_set ha
    have hdiff_lt : x i - t < 0 := by
      simpa [interior_Iic] using hdiff_mem
    have hdiv_lt_zero : (x i - t) / τ < 0 := by
      have : x i - t < 0 * τ := by
        simpa using hdiff_lt
      exact (div_lt_iff₀ hτ).2 this
    have hexp_lt_one : Real.exp ((x i - t) / τ) < 1 := by
      exact (Real.exp_lt_one_iff).2 hdiv_lt_zero
    have hstrict : τ * Real.exp ((x i - t) / τ) < y i := by
      have hmul : τ * Real.exp ((x i - t) / τ) < τ := by
        simpa [mul_comm] using (mul_lt_mul_of_pos_left hexp_lt_one hτ)
      simpa [hy_eq] using hmul
    simpa [z0, hy_eq] using
      (ExponentialCone.mem_interior_closure_iff (x i - t) (y i) τ).2 ⟨hτ, hstrict⟩
  · have hnontrivial : Nontrivial ι := not_subsingleton_iff_nontrivial.1 hsub
    let z0 := coordinate (ι := ι) i p
    obtain ⟨s, hscont, hsp, hscoord⟩ :=
      @coordinate_has_global_section ι _ hnontrivial p i
    rw [mem_interior_iff_mem_nhds]
    have hpnhds : closure (relativeDomain (ι := ι)) ∈ 𝓝 p := (mem_interior_iff_mem_nhds).1 hp
    have hpre : s ⁻¹' closure (relativeDomain (ι := ι)) ∈ 𝓝 z0 := by
      have hbase : closure (relativeDomain (ι := ι)) ∈ 𝓝 (s z0) := by simpa [z0, hsp] using hpnhds
      exact hscont.continuousAt.preimage_mem_nhds hbase
    refine mem_of_superset hpre ?_
    intro z hz
    have hsz : s z ∈ closure (relativeDomain (ι := ι)) := hz
    have hcoord_closure :
        coordinate (ι := ι) i (s z) ∈ closure ExponentialCone.domain :=
      coordinate_mem_closure_of_mem_closure (ι := ι) hsz i
    simpa [hscoord z] using hcoord_closure

/-- The intrinsic interior of the closed normalized lifted cone is
exactly the strict coordinatewise exponential-cone slice on the normalization hyperplane. -/
theorem mem_interior_closure_relativeDomain_iff
    (p : normalization (ι := ι)) :
    p ∈ interior (closure (relativeDomain (ι := ι))) ↔
      p ∈ strictDomain (ι := ι) := by
  constructor
  · intro hp
    rw [strictDomain]
    refine mem_iInter.2 ?_
    intro i
    have hcoord :
        coordinate (ι := ι) i p ∈ interior (closure ExponentialCone.domain) :=
      coordinate_mem_interior_closure_of_mem_interior_closure
        (ι := ι) hp i
    rcases hzi : coordinate (ι := ι) i p with ⟨⟨x, y⟩, τ⟩
    have hstrict :
        0 < τ ∧ τ * Real.exp (x / τ) < y :=
      (ExponentialCone.mem_interior_closure_iff x y τ).1 (by simpa [hzi] using hcoord)
    simpa [hzi] using (ExponentialCone.mem_interior_iff x y τ).2 hstrict
  · intro hpstrict
    exact strictDomain_subset_interior_closure (ι := ι) hpstrict

/-- The canonical bundled barrier map on the intrinsic interior of the closed normalized lifted
region `closure relativeDomain`, obtained by restricting the hyperplane bridge
once more to the intrinsic interior. -/
abbrev relativeBarrierMap :
    C(interior (closure (relativeDomain (ι := ι))), ℝ) where
  toFun := (interior (closure (relativeDomain (ι := ι)))).domRestrict
    hyperplaneBarrier
  -- Strict coordinate membership gives continuity of each scalar summand.
  continuous_toFun := by
    have hcoord_mem :
        ∀ p : interior (closure (relativeDomain (ι := ι))), ∀ i : ι,
          coordinate (ι := ι) i p.1 ∈ interior ExponentialCone.domain := by
      intro p i
      have hpstrict :
          p.1 ∈ strictDomain (ι := ι) :=
        (mem_interior_closure_relativeDomain_iff
          (ι := ι) p.1).1 p.2
      simpa [strictDomain] using mem_iInter.1 hpstrict i
    have hsum :
        Continuous fun p : interior (closure (relativeDomain (ι := ι))) ↦
          ∑ i : ι, ExponentialCone.barrier (coordinate (ι := ι) i p.1) := by
      classical
      have hsummand (i : ι) :
          Continuous fun p : interior (closure (relativeDomain (ι := ι))) ↦
            ExponentialCone.barrier (coordinate (ι := ι) i p.1) := by
        refine continuous_iff_continuousAt.2 ?_
        intro p
        have hz : coordinate (ι := ι) i p.1 ∈ interior ExponentialCone.domain :=
          hcoord_mem p i
        have hbar :
            ContinuousAt ExponentialCone.barrier
              (coordinate (ι := ι) i p.1) :=
          ExponentialCone.continuousOn_barrier_interior.continuousAt
            (isOpen_interior.mem_nhds hz)
        have hcoordCont :
            Continuous fun p : interior (closure (relativeDomain (ι := ι))) ↦
              coordinate (ι := ι) i p.1 :=
          (continuous_coordinate (ι := ι) i).comp continuous_subtype_val
        let coordOnInterior : interior (closure (relativeDomain (ι := ι))) → ((ℝ × ℝ) × ℝ) :=
          fun q ↦ coordinate (ι := ι) i q.1
        have hcoordAt : ContinuousAt coordOnInterior p := by
          simpa [coordOnInterior] using hcoordCont.continuousAt
        have hbar' : ContinuousAt ExponentialCone.barrier (coordOnInterior p) := by
          simpa [coordOnInterior] using hbar
        exact hbar'.comp hcoordAt
      exact continuous_finsetSum Finset.univ (fun i _ ↦ hsummand i)
    change Continuous (fun p : interior (closure (relativeDomain (ι := ι))) ↦ hyperplaneBarrier p.1)
    simpa only [hyperplaneBarrier_eq_sum_coordinates] using hsum

/-- Evaluating the canonical bundled barrier map agrees with the ambient hyperplane restriction. -/
theorem relativeBarrierMap_apply
    (p : interior (closure (relativeDomain (ι := ι)))) :
    relativeBarrierMap p = hyperplaneBarrier p.1 :=
  rfl

/-- The strict coordinatewise slice of the normalized lifted cone is
nonempty. -/
private lemma strictDomain_nonempty :
    (strictDomain (ι := ι)).Nonempty := by
  classical
  by_cases hι : IsEmpty ι
  · let p0 : Point ι := (0, 0, 0, 0)
    have hp0H : p0 ∈ normalization := by
      rw [mem_normalization_iff]
      simp
    let p : normalization (ι := ι) := ⟨p0, hp0H⟩
    refine ⟨p, ?_⟩
    -- With no coordinates, the strict intersection is the whole hyperplane.
    simp [strictDomain]
  · have hne : Nonempty ι := not_isEmpty_iff.mp hι
    let τ : ℝ := Fintype.card ι
    let x : EuclideanSpace ℝ ι := 0
    let y : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ 1
    let t : ℝ := τ ^ 2
    have hτ : 0 < τ := by
      dsimp [τ]
      exact_mod_cast Fintype.card_pos_iff.mpr hne
    have hsum : ∑ i : ι, y i = τ := by
      simp [y, τ]
    have hpH : (x, y, t, τ) ∈ normalization := by
      exact (mem_normalization_iff).2 hsum
    let p : normalization (ι := ι) := ⟨(x, y, t, τ), hpH⟩
    refine ⟨p, ?_⟩
    -- Each coordinate has positive `τ` and positive slack `1 - τ * exp (-τ)`.
    rw [strictDomain]
    refine mem_iInter.2 ?_
    intro i
    have hratio : (x i - t) / τ = -τ := by
      dsimp [x, t]
      field_simp [hτ.ne']
      ring
    have hcard_lt_exp : τ < Real.exp τ := by
      have hexp := Real.add_one_lt_exp hτ.ne'
      linarith
    have hslack : τ * Real.exp ((x i - t) / τ) < y i := by
      have hdiv : τ / Real.exp τ < 1 := by
        exact (div_lt_one (Real.exp_pos τ)).2 hcard_lt_exp
      simpa [y, hratio, div_eq_mul_inv, Real.exp_neg, mul_comm, mul_left_comm, mul_assoc]
        using hdiv
    exact (ExponentialCone.mem_interior_iff _ _ _).2 ⟨hτ, hslack⟩

/-- A frontier point of the normalized lifted cone has at least one
scalar coordinate on the frontier of `closure ExponentialCone.domain`. -/
private lemma
    exists_coordinate_mem_frontier_of_mem_frontier
    [Nonempty ι] {pBar : normalization (ι := ι)} (hpBar : pBar ∈ frontier (closure (relativeDomain (ι := ι)))) :
    ∃ i : ι, coordinate (ι := ι) i pBar ∈ frontier (closure ExponentialCone.domain) := by
  classical
  have hpBar_mem : pBar ∈ closure (relativeDomain (ι := ι)) := by
    simpa [frontier, closure_closure] using hpBar.1
  have hpBar_not_int : pBar ∉ interior (closure (relativeDomain (ι := ι))) := by
    simpa [frontier, closure_closure] using hpBar.2
  by_contra hnone
  have hcoord_int :
      ∀ i : ι, coordinate (ι := ι) i pBar ∈ interior (closure ExponentialCone.domain) := by
    intro i
    have hcoord_mem :
        coordinate (ι := ι) i pBar ∈ closure ExponentialCone.domain :=
      coordinate_mem_closure_of_mem_closure (ι := ι) hpBar_mem i
    have hnot_front :
        coordinate (ι := ι) i pBar ∉ frontier (closure ExponentialCone.domain) := by
      exact not_exists.mp hnone i
    exact (mem_interior_iff_notMem_frontier hcoord_mem).2 hnot_front
  have hpBar_strict :
      pBar ∈ strictDomain (ι := ι) := by
    rw [strictDomain]
    refine mem_iInter.2 ?_
    intro i
    rcases hzi : coordinate (ι := ι) i pBar with ⟨⟨x, y⟩, τ⟩
    have hstrict :
        0 < τ ∧ τ * Real.exp (x / τ) < y :=
      (ExponentialCone.mem_interior_closure_iff x y τ).1 (by simpa [hzi] using hcoord_int i)
    simpa [hzi] using (ExponentialCone.mem_interior_iff x y τ).2 hstrict
  exact hpBar_not_int <|
    (mem_interior_closure_relativeDomain_iff
      (ι := ι) pBar).2 hpBar_strict

/-- Every convergent normalized coordinate sequence contributes an
eventual lower bound for its scalar barrier summand. -/
private lemma exists_eventual_lower_bound_coordinate
    (x : ℕ → interior (closure (relativeDomain (ι := ι)))) {pBar : normalization (ι := ι)}
    (hx : Tendsto (fun k ↦ (x k : normalization (ι := ι))) atTop (nhds pBar)) (j : ι) :
    ∃ c : ℝ,
      ∀ᶠ k in atTop,
        c ≤ ExponentialCone.barrier (coordinate (ι := ι) j (x k).1) := by
  let zSeq : ℕ → interior (closure ExponentialCone.domain) := fun k ↦
    ⟨coordinate j (x k).1,
      coordinate_mem_interior_closure_of_mem_interior_closure (x k).2 j⟩
  let zBar := coordinate j pBar
  have hz : Tendsto (fun k ↦ (zSeq k).1) atTop (nhds zBar) :=
    ((continuous_coordinate j).tendsto pBar).comp hx
  have hpBar : pBar ∈ closure (relativeDomain (ι := ι)) :=
    isClosed_closure.mem_of_tendsto hx (Eventually.of_forall fun k ↦ interior_subset (x k).2)
  have hzBar : zBar ∈ closure ExponentialCone.domain :=
    coordinate_mem_closure_of_mem_closure hpBar j
  by_cases hfront : zBar ∈ frontier (closure ExponentialCone.domain)
  · refine ⟨0, ?_⟩
    exact (tendsto_atTop.1
      (ExponentialCone.tendsto_barrier_atTop_of_tendsto_frontier zSeq hz hfront)) 0
  · have hclosedInt : zBar ∈ interior (closure ExponentialCone.domain) :=
      (mem_interior_iff_notMem_frontier hzBar).2 hfront
    have hopenInt (p : interior (closure ExponentialCone.domain)) :
        p.1 ∈ interior ExponentialCone.domain := by
      rcases p with ⟨⟨⟨a, b⟩, c⟩, hp⟩
      exact (ExponentialCone.mem_interior_iff a b c).2
        ((ExponentialCone.mem_interior_closure_iff a b c).1 hp)
    have hInt : zBar ∈ interior ExponentialCone.domain := hopenInt ⟨zBar, hclosedInt⟩
    let wSeq : ℕ → interior ExponentialCone.domain := fun k ↦ ⟨(zSeq k).1, hopenInt (zSeq k)⟩
    let wBar : interior ExponentialCone.domain := ⟨zBar, hInt⟩
    have hw : Tendsto wSeq atTop (nhds wBar) := tendsto_subtype_rng.2 hz
    have hcont : Continuous (fun w : interior ExponentialCone.domain ↦ ExponentialCone.barrier w.1) :=
      continuousOn_iff_continuous_domRestrict.1 ExponentialCone.continuousOn_barrier_interior
    have hlim := (hcont.tendsto wBar).comp hw
    refine ⟨ExponentialCone.barrier zBar - 1, ?_⟩
    have hlt : ExponentialCone.barrier zBar - 1 < ExponentialCone.barrier zBar := by linarith
    exact (hlim.eventually (eventually_gt_nhds hlt)).mono fun _ h ↦ h.le

/-- Restricting `Ψ_L(x, y, t, τ)` to the hyperplane `∑ i, y^(i) = τ` yields a
barrier function on the closed normalized lifted log-sum-exp region
`closure relativeDomain`, viewed in its intrinsic relative ambient space. -/
instance isBarrierFunctionOn :
    IsBarrierFunctionOn
      (closure (relativeDomain (ι := ι)))
      relativeBarrierMap := by
  refine { toFact := ⟨isClosed_closure⟩, interior_nonempty := ?_,
           tendsTo_atTop_of_tendsto_frontier := ?_ }
  · -- First produce an explicit strict feasible point and push it into the intrinsic interior.
    rcases strictDomain_nonempty (ι := ι) with ⟨p, hp⟩
    exact ⟨p, strictDomain_subset_interior_closure (ι := ι) hp⟩
  · intro x pBar hx hpBar
    classical
    by_cases hι : IsEmpty ι
    · -- In the empty-index case, the relative domain is all of the normalization hyperplane, so the frontier is empty.
      have hD : relativeDomain (ι := ι) = Set.univ := by
        ext p
        rw [mem_relativeDomain_iff_forall_coordinate]
        simp
      simp [hD] at hpBar
    · have hne : Nonempty ι := not_isEmpty_iff.mp hι
      obtain ⟨i, hi⟩ :=
        @exists_coordinate_mem_frontier_of_mem_frontier ι _ hne _ hpBar
      let activeSeq : ℕ → interior (closure ExponentialCone.domain) := fun k ↦
        let hz :
            coordinate (ι := ι) i (x k).1 ∈ interior (closure ExponentialCone.domain) :=
          coordinate_mem_interior_closure_of_mem_interior_closure
            (ι := ι) (x k).2 i
        ⟨coordinate (ι := ι) i (x k).1, hz⟩
      have hactiveSeq :
          Tendsto (fun k ↦ (activeSeq k : ((ℝ × ℝ) × ℝ))) atTop
            (nhds (coordinate (ι := ι) i pBar)) := by
        have hcoord :
            Tendsto (fun k ↦ coordinate (ι := ι) i (x k).1) atTop
              (nhds (coordinate (ι := ι) i pBar)) := by
          exact ((continuous_coordinate i).tendsto pBar).comp hx
        simpa [activeSeq] using hcoord
      have hactive :
          Tendsto (fun k ↦ ExponentialCone.barrier (coordinate (ι := ι) i (x k).1))
            atTop atTop := by
        simpa [activeSeq] using
          ExponentialCone.tendsto_barrier_atTop_of_tendsto_frontier
            (z := activeSeq) hactiveSeq hi
      choose c hc using
        fun j : ι ↦
          exists_eventual_lower_bound_coordinate
            (ι := ι) x hx j
      have hsum_lower :
          ∀ᶠ k in atTop,
            Finset.sum (Finset.univ.erase i) c ≤
              Finset.sum (Finset.univ.erase i)
                (fun j ↦ ExponentialCone.barrier (coordinate (ι := ι) j (x k).1)) := by
        -- Every inactive coordinate contributes an eventual lower bound.
        filter_upwards
          [(Finset.eventually_all (Finset.univ.erase i)).2
            (fun j hj ↦ hc j)] with k hk
        exact Finset.sum_le_sum (fun j hj ↦ hk j hj)
      let C : ℝ := Finset.sum (Finset.univ.erase i) c
      have hshift :
          Tendsto
            (fun k ↦ C + ExponentialCone.barrier (coordinate (ι := ι) i (x k).1))
            atTop atTop := by
        -- Adding the finite inactive lower-bound constant preserves divergence to `+∞`.
        have hadd : Tendsto (fun t : ℝ ↦ C + t) atTop atTop := by
          rw [Filter.Tendsto]
          simpa [Filter.map_map, add_comm, add_left_comm, add_assoc] using
            le_of_eq (Filter.map_add_atTop_eq C)
        exact hadd.comp hactive
      have hdom :
          ∀ᶠ k in atTop,
            C + ExponentialCone.barrier (coordinate (ι := ι) i (x k).1) ≤
              relativeBarrierMap (x k) := by
        filter_upwards [hsum_lower] with k hk
        have hleft :
            C + ExponentialCone.barrier (coordinate (ι := ι) i (x k).1) ≤
              Finset.sum (Finset.univ.erase i)
                (fun j ↦ ExponentialCone.barrier (coordinate (ι := ι) j (x k).1)) +
                ExponentialCone.barrier (coordinate (ι := ι) i (x k).1) := by
          have hk' :
              C ≤
                Finset.sum (Finset.univ.erase i)
                  (fun j ↦ ExponentialCone.barrier (coordinate (ι := ι) j (x k).1)) := by
            simpa [C] using hk
          linarith
        have hsum_eq :
            Finset.sum (Finset.univ.erase i)
                (fun j ↦ ExponentialCone.barrier (coordinate (ι := ι) j (x k).1)) +
              ExponentialCone.barrier (coordinate (ι := ι) i (x k).1) =
                relativeBarrierMap (x k) := by
          rw [relativeBarrierMap_apply,
            hyperplaneBarrier_eq_sum_coordinates]
          exact Finset.sum_erase_add
              (Finset.univ : Finset ι)
              (fun j ↦ ExponentialCone.barrier (coordinate (ι := ι) j (x k).1))
              (by simp : i ∈ (Finset.univ : Finset ι))
        exact le_trans hleft (le_of_eq hsum_eq)
      exact tendsto_atTop_mono' atTop hdom hshift

end LiftedLogSumExp

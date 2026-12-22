/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yunfei Zhang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.Halfspace
public import ReasLib.Analysis.Convex.SupportFunction.Coordinate

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp

/-!
# Systems of closed half-spaces

A system of coordinate inequalities defines a closed convex feasible set.
The coordinate support function characterizes containment in a half-space,
and full dimensionality gives an interior point under the stated hypotheses.
Interior points have positive slack for each nonzero row. Nonnegative
combinations of rows certify additional half-space inequalities on the
feasible set.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 17.
-/

public section

open scoped BigOperators Matrix

/-- A closed coordinate half-space is represented by a nonzero normal `xStar` and a
real threshold `muStar`. Its points satisfy `x ⬝ᵥ xStar ≤ muStar`. -/
structure HalfspaceRep (n : Nat) where
  xStar : Fin n → Real
  muStar : Real
  hxStar : xStar ≠ 0

/-- The closed half-space represented by `r`. -/
@[expose] def HalfspaceRep.set {n : Nat} (r : HalfspaceRep n) : Set (Fin n → Real) :=
  {x : Fin n → Real | x ⬝ᵥ r.xStar ≤ r.muStar}

/-- The feasible set of a system of coordinate inequalities contains the points `x` with
`x ⬝ᵥ p.1 ≤ p.2` for every constraint pair `p ∈ Sstar`. -/
@[expose] def intersectionOfHalfspaces {n : Nat} (Sstar : Set ((Fin n → Real) × Real)) : Set (Fin n → Real) :=
  {x : Fin n → Real | ∀ p ∈ Sstar, x ⬝ᵥ p.1 ≤ p.2}

/-- A point belongs to the intersection of half-spaces indexed by the range of the
coefficient pairs exactly when it satisfies every row inequality. -/
lemma mem_intersectionOfHalfspaces_range_iff
    {I : Type*} {n : ℕ} (a : I → (Fin n → ℝ)) (α : I → ℝ) (x : Fin n → ℝ) :
    x ∈ intersectionOfHalfspaces (n := n) (Set.range fun i => (a i, α i)) ↔
      ∀ i, dotProduct (a i) x ≤ α i := by
  constructor
  · intro hx i
    -- Unpack the range-indexed membership and specialize it to the row `(a i, α i)`.
    have hx' : ∀ p ∈ Set.range (fun i => (a i, α i)), x ⬝ᵥ p.1 ≤ p.2 := by
      simpa [intersectionOfHalfspaces] using hx
    simpa [dotProduct_comm] using hx' (a i, α i) ⟨i, rfl⟩
  · intro hx
    -- Conversely, every pointwise inequality supplies the matching half-space condition.
    have hx' : ∀ p ∈ Set.range (fun i => (a i, α i)), x ⬝ᵥ p.1 ≤ p.2 := by
      intro p hp
      rcases hp with ⟨i, rfl⟩
      simpa [dotProduct_comm] using hx i
    simpa [intersectionOfHalfspaces] using hx'

/-- The feasible set of a system of coordinate inequalities is convex. -/
theorem convex_intersectionOfHalfspaces {n : Nat} (Sstar : Set ((Fin n → Real) × Real)) :
    Convex ℝ (intersectionOfHalfspaces (n := n) Sstar) := by
  change Convex ℝ {x : Fin n → ℝ | ∀ p ∈ Sstar, x ⬝ᵥ p.1 ≤ p.2}
  simpa only [SetCoe.forall] using
    (isClosed_and_convex_setOf_dotProduct_le n Sstar (fun p => p.1.1) (fun p => p.1.2)).2

/-- The feasible set of a system of coordinate inequalities is closed. -/
theorem isClosed_intersectionOfHalfspaces {n : Nat} (Sstar : Set ((Fin n → Real) × Real)) :
    IsClosed (intersectionOfHalfspaces (n := n) Sstar) := by
  change IsClosed {x : Fin n → ℝ | ∀ p ∈ Sstar, x ⬝ᵥ p.1 ≤ p.2}
  simpa only [SetCoe.forall] using
    (isClosed_and_convex_setOf_dotProduct_le n Sstar (fun p => p.1.1) (fun p => p.1.2)).1

/-- Containment in a half-space is equivalent to a pointwise dot-product bound. -/
lemma halfspaceRep_set_superset_iff_forall_dot_le {n : Nat} (C : Set (Fin n → Real))
    (r : HalfspaceRep n) :
    r.set ⊇ C ↔ ∀ x ∈ C, x ⬝ᵥ r.xStar ≤ r.muStar := by
  constructor
  · intro h x hx
    have hx' : x ∈ r.set := h hx
    simpa [HalfspaceRep.set] using hx'
  · intro h x hx
    have hx' : x ⬝ᵥ r.xStar ≤ r.muStar := h x hx
    change x ∈ r.set
    simpa [HalfspaceRep.set] using hx'

/-- A support-function bound is equivalent to a pointwise dot-product bound. -/
lemma HalfspaceRep.supportFunction_le_iff {n : Nat} (C : Set (Fin n → Real))
    (r : HalfspaceRep n) (hC : C.Nonempty)
    (hbd : BddAbove {t : ℝ | ∃ y ∈ C, t = dotProduct r.xStar y}) :
    supportFunction C r.xStar ≤ r.muStar ↔
      ∀ x ∈ C, dotProduct r.xStar x ≤ r.muStar := by
  have hbdd : BddAbove ((fun x => dotProduct x r.xStar) '' C) := by
    convert hbd using 1
    ext t
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact exists_congr fun y => and_congr_right fun _ => by rw [dotProduct_comm y r.xStar, eq_comm]
  simpa only [Set.subset_def, Set.mem_ofPred_eq, dotProduct_comm r.xStar] using
    (subset_halfspace_iff_supportFunction_le C r.xStar r.muStar hC hbdd).symm

/-- A represented half-space contains a nonempty set with bounded dot products in its normal
direction exactly when its threshold bounds that set's real support in that direction. -/
lemma HalfspaceRep.subset_iff_supportFunction_le {n : Nat} (C : Set (Fin n → Real))
    (r : HalfspaceRep n) (hC : C.Nonempty)
    (hbd : BddAbove {t : ℝ | ∃ y ∈ C, t = dotProduct r.xStar y}) :
    r.set ⊇ C ↔ supportFunction C r.xStar ≤ r.muStar := by
  rw [halfspaceRep_set_superset_iff_forall_dot_le, HalfspaceRep.supportFunction_le_iff C r hC hbd]
  simp only [dotProduct_comm r.xStar]

/-- If the real-height epigraph of the coordinate support function of `D` contains
all constraint pairs, every point of `D` satisfies the coordinate inequalities. -/
lemma subset_intersectionOfHalfspaces_of_subset_supportEpigraph {n : Nat}
    (Sstar : Set ((Fin n → Real) × Real)) {D : Set (Fin n → Real)}
    {g : (Fin n → Real) → EReal} (hg : g = SupportFunction.coordinate D)
    (hSstar : Sstar ⊆ epigraph (S := (Set.univ : Set (Fin n → Real))) g) :
    D ⊆ intersectionOfHalfspaces (n := n) Sstar := by
  intro x hx p hp
  have hle : g p.1 ≤ (p.2 : EReal) := (mem_epigraph_univ_iff (f := g)).1 (hSstar hp)
  rw [hg] at hle
  exact (SupportFunction.coordinate_le_coe_iff D p.1 p.2).1 hle x hx

/-- At a feasible point, the dot product with a nonnegatively weighted sum of
constraint normals is at most the same weighted sum of their heights. -/
lemma conicSum_snd_nonneg_of_mem_intersectionOfHalfspaces {n m : Nat}
    {Sstar : Set ((Fin n → Real) × Real)} {x0 : Fin n → Real}
    (hx0 : x0 ∈ intersectionOfHalfspaces (n := n) Sstar)
    (p : Fin m → (Fin n → Real) × Real) (lam : Fin m → Real)
    (hp : ∀ i, p i ∈ Sstar) (hlam : ∀ i, 0 ≤ lam i) :
    x0 ⬝ᵥ (∑ i, lam i • (p i).1) ≤ ∑ i, lam i * (p i).2 := by
  classical
  have hx0' : ∀ q ∈ Sstar, x0 ⬝ᵥ q.1 ≤ q.2 := by
    simpa [intersectionOfHalfspaces] using hx0
  have hle_i : ∀ i, lam i * (x0 ⬝ᵥ (p i).1) ≤ lam i * (p i).2 := by
    intro i
    have hq : x0 ⬝ᵥ (p i).1 ≤ (p i).2 := hx0' (p i) (hp i)
    exact mul_le_mul_of_nonneg_left hq (hlam i)
  have hsum :
      ∑ i, lam i * (x0 ⬝ᵥ (p i).1) ≤ ∑ i, lam i * (p i).2 := by
    refine Finset.sum_le_sum ?_
    intro i hi
    exact hle_i i
  have hdot :
      x0 ⬝ᵥ (∑ i, lam i • (p i).1) = ∑ i, lam i * (x0 ⬝ᵥ (p i).1) := by
    calc
      x0 ⬝ᵥ (∑ i, lam i • (p i).1) = ∑ i, x0 ⬝ᵥ lam i • (p i).1 := by
        simpa using
          (dotProduct_sum (u := x0) (s := (Finset.univ : Finset (Fin m)))
            (v := fun i => lam i • (p i).1))
      _ = ∑ i, lam i * (x0 ⬝ᵥ (p i).1) := by
        simp [dotProduct_smul, smul_eq_mul]
  simpa [hdot] using hsum

/-- Full dimensionality and a nonzero normal force the intersection of half-spaces to be nonempty. -/
lemma intersectionOfHalfspaces_ne_empty_of_full_dim {n : Nat}
    (Sstar : Set ((Fin n → Real) × Real))
    (hC_dim :
      Module.finrank Real
          (affineSpan Real (intersectionOfHalfspaces (n := n) Sstar)).direction = n)
    (r : HalfspaceRep n) :
    intersectionOfHalfspaces (n := n) Sstar ≠ (∅ : Set (Fin n → Real)) := by
  classical
  let C : Set (Fin n → Real) := intersectionOfHalfspaces (n := n) Sstar
  have hC_dim' :
      Module.finrank Real (affineSpan Real C).direction = n := by
    simpa [C] using hC_dim
  intro hC_empty
  have hspan : affineSpan Real C = ⊥ := (affineSpan_eq_bot (k := Real) (s := C)).2 hC_empty
  have hfin : Module.finrank Real (affineSpan Real C).direction = 0 := by
    simp [hspan]
  have hn0 : n = 0 := by
    have : (0 : Nat) = n := by
      simpa [hfin] using hC_dim'
    exact this.symm
  subst hn0
  have hxzero : r.xStar = 0 := by
    funext i
    exact (Fin.elim0 i)
  exact r.hxStar hxzero

/-- A nonempty full-dimensional feasible set has nonempty ordinary interior. -/
lemma exists_mem_interior_intersectionOfHalfspaces_of_full_dim {n : Nat}
    (Sstar : Set ((Fin n → Real) × Real))
    (hC_ne : intersectionOfHalfspaces (n := n) Sstar ≠ (∅ : Set (Fin n → Real)))
    (hC_dim :
      Module.finrank Real
          (affineSpan Real (intersectionOfHalfspaces (n := n) Sstar)).direction = n) :
    ∃ x, x ∈ interior (intersectionOfHalfspaces (n := n) Sstar) := by
  classical
  let C : Set (Fin n → Real) := intersectionOfHalfspaces (n := n) Sstar
  have hCconv : Convex ℝ C := convex_intersectionOfHalfspaces (n := n) Sstar
  have hC_nonempty : C.Nonempty := Set.nonempty_iff_ne_empty.mpr hC_ne
  have hfin : Module.finrank Real (Fin n → Real) = n := by
    calc
      Module.finrank Real (Fin n → Real) = Fintype.card (Fin n) := by
        exact (Module.finrank_fintype_fun_eq_card (R := Real) (η := Fin n))
      _ = n := by simp
  have hdir_top : (affineSpan Real C).direction = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa [C, hfin] using hC_dim
  have hspan_nonempty : (affineSpan Real C : Set (Fin n → Real)).Nonempty := by
    rcases hC_nonempty with ⟨x, hx⟩
    exact ⟨x, (subset_affineSpan Real C) hx⟩
  have hspan_top : affineSpan Real C = ⊤ := by
    exact
      (AffineSubspace.direction_eq_top_iff_of_nonempty (s := affineSpan Real C) hspan_nonempty).1
        hdir_top
  have hinterior : (interior C).Nonempty := by
    exact (Convex.interior_nonempty_iff_affineSpan_eq_top (s := C) hCconv).2 hspan_top
  rcases hinterior with ⟨x, hx⟩
  exact ⟨x, hx⟩

/-- Interior points of a closed half-space with nonzero normal satisfy the strict inequality. -/
lemma mem_interior_halfspace_le_imp_dot_lt {n : Nat} {v : Fin n → Real} {μ : Real}
    {x : Fin n → Real} (hv : v ≠ 0)
    (hx : x ∈ interior {y : Fin n → Real | y ⬝ᵥ v ≤ μ}) :
    x ⬝ᵥ v < μ := by
  classical
  let f : (Fin n → Real) →ₗ[Real] Real :=
    { toFun := fun y => dotProduct y v
      map_add' := by intro y z; simp
      map_smul' := by intro a y; simp [smul_eq_mul] }
  have hsurj : Function.Surjective f := by
    classical
    obtain ⟨i, hvi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      have hv0 : v = 0 := by
        funext j
        by_contra hvj
        exact h ⟨j, hvj⟩
      exact hv hv0
    intro t
    refine ⟨Pi.single i (t / v i), ?_⟩
    have hdot : dotProduct v (Pi.single i (t / v i)) = v i * (t / v i) := by
      simp [dotProduct_single]
    have hdot' : dotProduct (Pi.single i (t / v i)) v = v i * (t / v i) := by
      simp [dotProduct_comm, hdot]
    have hmul : v i * (t / v i) = t := by
      field_simp [hvi]
    simpa [f, hmul] using hdot'
  have hcont : Continuous f := LinearMap.continuous_of_finiteDimensional f
  have hopen : IsOpenMap f :=
    (LinearMap.isOpenMap_of_finiteDimensional (f := f) hsurj)
  have hpre :
      f ⁻¹' interior (Set.Iic μ) = interior (f ⁻¹' Set.Iic μ) :=
    (IsOpenMap.preimage_interior_eq_interior_preimage (f := f) hopen hcont (Set.Iic μ))
  have hx' : x ∈ f ⁻¹' interior (Set.Iic μ) := by
    have hx'' : x ∈ interior (f ⁻¹' Set.Iic μ) := by
      simpa [f, Set.preimage, Set.Iic] using hx
    simpa [hpre.symm] using hx''
  have hx'' : f x ∈ interior (Set.Iic μ) := by
    simpa [Set.preimage] using hx'
  have hx''' : f x ∈ Set.Iio μ := by
    simpa [interior_Iic] using hx''
  simpa [Set.Iio, f] using hx'''

/-- An interior point of a consistent indexed feasible set has strictly positive slack
for every row whose coefficient pair is nonzero. -/
lemma positive_slack_of_mem_interior_of_ne_zero_row
    {I : Type*} {n : ℕ} (a : I → (Fin n → ℝ)) (α : I → ℝ)
    (hconsistent : ∃ x : Fin n → ℝ, ∀ i, dotProduct (a i) x ≤ α i)
    {xbar : Fin n → ℝ}
    (hxbar : xbar ∈ interior {x : Fin n → ℝ | ∀ i, dotProduct (a i) x ≤ α i})
    {i : I} (hi : (a i, α i) ≠ 0) :
    0 < α i - dotProduct (a i) xbar := by
  by_cases hai0 : a i = 0
  · rcases hconsistent with ⟨x, hx⟩
    -- When the normal vanishes, consistency forces `α i ≥ 0`; the row being nonzero then
    -- upgrades this to strict positivity.
    have hα_nonneg : 0 ≤ α i := by
      simpa [hai0] using hx i
    have hα_ne : α i ≠ 0 := by
      intro hα0
      apply hi
      ext <;> simp [hai0, hα0]
    have hα_pos : 0 < α i := lt_of_le_of_ne hα_nonneg (by simpa [eq_comm] using hα_ne)
    simpa [hai0] using hα_pos
  ·
    have hsubset :
        {x : Fin n → ℝ | ∀ j, dotProduct (a j) x ≤ α j} ⊆
          {x : Fin n → ℝ | x ⬝ᵥ a i ≤ α i} := by
      intro x hx
      simpa [dotProduct_comm] using hx i
    have hxbar_halfspace : xbar ∈ interior {x : Fin n → ℝ | x ⬝ᵥ a i ≤ α i} :=
      interior_mono hsubset hxbar
    -- The interior-point argument for one half-space supplies the strict inequality.
    have hstrict : dotProduct xbar (a i) < α i :=
      mem_interior_halfspace_le_imp_dot_lt (v := a i) (μ := α i) hai0 hxbar_halfspace
    exact sub_pos.mpr (by simpa [dotProduct_comm] using hstrict)

/-- Interior points satisfy every defining inequality strictly when the constraint set excludes zero. -/
lemma strict_dot_lt_of_mem_interior_intersectionOfHalfspaces {n : Nat}
    (Sstar : Set ((Fin n → Real) × Real))
    (hC_ne : intersectionOfHalfspaces (n := n) Sstar ≠ (∅ : Set (Fin n → Real)))
    {xbar : Fin n → Real}
    (hxbar : xbar ∈ interior (intersectionOfHalfspaces (n := n) Sstar))
    (hSstar0 : (0 : (Fin n → Real) × Real) ∉ Sstar) :
    ∀ p ∈ Sstar, dotProduct xbar p.1 < p.2 := by
  classical
  intro p hp
  by_cases hzero : p.1 = 0
  ·
    rcases (Set.nonempty_iff_ne_empty.mpr hC_ne) with ⟨x0, hx0⟩
    have hx0' : ∀ q ∈ Sstar, x0 ⬝ᵥ q.1 ≤ q.2 := by
      simpa [intersectionOfHalfspaces] using hx0
    have hle : (0 : Real) ≤ p.2 := by
      have := hx0' p hp
      simpa [hzero] using this
    have hpne : p ≠ 0 := by
      intro h0
      exact hSstar0 (by simpa [h0] using hp)
    have hp2ne : p.2 ≠ 0 := by
      intro hmu
      apply hpne
      ext <;> simp [hzero, hmu]
    have hpos : 0 < p.2 := lt_of_le_of_ne hle (by simpa [eq_comm] using hp2ne)
    simpa [hzero] using hpos
  ·
    let C : Set (Fin n → Real) := intersectionOfHalfspaces (n := n) Sstar
    have hsubset : C ⊆ {x : Fin n → Real | x ⬝ᵥ p.1 ≤ p.2} := by
      intro x hx
      have hx' : ∀ q ∈ Sstar, x ⬝ᵥ q.1 ≤ q.2 := by
        simpa [C, intersectionOfHalfspaces] using hx
      exact hx' p hp
    have hxbar' : xbar ∈ interior {x : Fin n → Real | x ⬝ᵥ p.1 ≤ p.2} :=
      (interior_mono hsubset) hxbar
    exact
      mem_interior_halfspace_le_imp_dot_lt (v := p.1) (μ := p.2) hzero hxbar'

/-- A conic-combination certificate forces a finite intersection to lie in the target half-space. -/
lemma HalfspaceRep.iInter_subset_of_conic_certificate {n m : Nat}
    (r : HalfspaceRep n) (p : Fin m → (Fin n → Real) × Real) (lam : Fin m → Real)
    (hlam : ∀ i, 0 ≤ lam i)
    (hx : (∑ i, lam i • (p i).1) = r.xStar)
    (hmu : (∑ i, lam i * (p i).2) ≤ r.muStar) :
    (⋂ i : Fin m, {x : Fin n → Real | x ⬝ᵥ (p i).1 ≤ (p i).2}) ⊆ r.set := by
  intro x hxmem
  have hfeasible : x ∈ intersectionOfHalfspaces (Set.range p) := by
    change ∀ q ∈ Set.range p, x ⬝ᵥ q.1 ≤ q.2
    rintro _ ⟨i, rfl⟩
    exact Set.mem_iInter.mp hxmem i
  have hle := conicSum_snd_nonneg_of_mem_intersectionOfHalfspaces
    (Sstar := Set.range p) hfeasible p lam (fun i => ⟨i, rfl⟩) hlam
  rw [hx] at hle
  exact hle.trans hmu

/-- The full intersection of half-spaces is contained in any finite sub-intersection. -/
lemma intersectionOfHalfspaces_subset_iInter_of_mem {n m : Nat}
    (Sstar : Set ((Fin n → Real) × Real)) (p : Fin m → (Fin n → Real) × Real)
    (hp : ∀ i, p i ∈ Sstar) :
    intersectionOfHalfspaces (n := n) Sstar ⊆
      (⋂ i : Fin m, {x : Fin n → Real | x ⬝ᵥ (p i).1 ≤ (p i).2}) := by
  intro x hx
  have hx' : ∀ q ∈ Sstar, x ⬝ᵥ q.1 ≤ q.2 := by
    simpa [intersectionOfHalfspaces] using hx
  refine Set.mem_iInter.mpr ?_
  intro i
  have hineq := hx' (p i) (hp i)
  simpa using hineq

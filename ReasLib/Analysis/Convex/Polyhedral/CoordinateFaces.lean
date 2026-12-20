/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Projection
public import ReasLib.Analysis.Convex.Polyhedral.CoordinateHalfspaces
public import ReasLib.Analysis.Convex.Face.RelativeInterior
public import ReasLib.Analysis.Normed.ClosedBall

/-!
# Faces of coordinate polyhedra

A convex face of a polyhedron in real coordinate space is itself polyhedral.
For a nonempty convex face, the defining inequalities that are tight at a
relative interior point cut the face out of the ambient polyhedron.

A finite halfspace presentation also implies that the family of faces is
finite, by classifying points according to which inequalities are tight.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 19.
-/

@[expose] public section

open scoped BigOperators Pointwise
open Topology

local notation "dotSublevel" => (fun (n : ℕ) (b : Fin n → ℝ) (β : ℝ) => Set.ofPred (fun x : Fin n → ℝ => x ⬝ᵥ b ≤ β))

/-- the empty set is polyhedral convex. -/
private lemma polyhedral_empty
    (n : ℕ) :
    IsPolyhedralConvexSet n (∅ : Set (Fin n → ℝ)) := by
  refine ⟨Unit, inferInstance, (fun _ => (0 : Fin n → ℝ)), (fun _ => (-1 : ℝ)), ?_⟩
  ext x
  simp

/-- a nonempty convex set in `Fin n → ℝ` has a relative interior point. -/
private lemma exists_mem_relativeInterior
    {n : ℕ} {F : Set (Fin n → ℝ)}
    (hconvF : Convex ℝ F) (hFne : F.Nonempty) :
    ∃ z, z ∈ euclideanRelativeInterior_fin n F := by
  let e := (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ))
  have hconvE : Convex ℝ (e.symm '' F) := by
    simpa using hconvF.linear_image e.symm.toLinearMap
  have hFneE : (e.symm '' F).Nonempty := by
    rcases hFne with ⟨x, hx⟩
    exact ⟨e.symm x, ⟨x, hx, rfl⟩⟩
  rcases euclideanRelativeInterior_nonempty_of_convex_of_nonempty hconvE hFneE with ⟨z, hz⟩
  refine ⟨e z, ?_⟩
  refine (mem_euclideanRelativeInterior_fin_iff (n := n) (C := F) (x := e z)).2 ?_
  change e.symm (e z) ∈ euclideanRelativeInterior n (e.symm '' F)
  rwa [e.symm_apply_apply]

/-- adding finitely many equality constraints to a finite half-space
representation preserves polyhedrality. -/
private lemma isPolyhedral_active_intersection
    {n m : ℕ} (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ)
    (A : Set (Fin m)) :
    IsPolyhedralConvexSet n
      ((⋂ j : Fin m, dotSublevel n (b j) (β j)) ∩
        ⋂ i ∈ A, {x : Fin n → ℝ | x ⬝ᵥ b i = β i}) := by
  classical
  let a : Fin m → Fin n → ℝ := fun i => if i ∈ A then b i else 0
  let α : Fin m → ℝ := fun i => if i ∈ A then β i else 0
  have hset :
      {x : Fin n → ℝ |
          (∀ i, x ⬝ᵥ a i = α i) ∧
            (∀ j, x ⬝ᵥ b j ≤ β j)} =
        ((⋂ j : Fin m, dotSublevel n (b j) (β j)) ∩
          ⋂ i ∈ A, {x : Fin n → ℝ | x ⬝ᵥ b i = β i}) := by
    ext x
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · refine Set.mem_iInter.2 ?_
        intro j
        have hxj : x ⬝ᵥ b j ≤ β j := hx.2 j
        simpa using hxj
      · refine Set.mem_iInter.2 ?_
        intro i
        refine Set.mem_iInter.2 ?_
        intro hiA
        have hxi : x ⬝ᵥ a i = α i := hx.1 i
        have hxi' : x ⬝ᵥ b i = β i := by
          simpa [a, α, hiA] using hxi
        simpa using hxi'
    · intro hx
      refine ⟨?_, ?_⟩
      · intro i
        by_cases hiA : i ∈ A
        ·
          have hxi : x ∈ {x : Fin n → ℝ | x ⬝ᵥ b i = β i} := by
            have hxi' := (Set.mem_iInter.1 hx.2) i
            exact (Set.mem_iInter.1 hxi') hiA
          simpa [a, α, hiA] using hxi
        ·
          simp [a, α, hiA]
      · intro j
        have hxj : x ∈ dotSublevel n (b j) (β j) := (Set.mem_iInter.1 hx.1) j
        simpa using hxj
  have hpoly :
      IsPolyhedralConvexSet n
        {x : Fin n → ℝ |
          (∀ i, x ⬝ᵥ a i = α i) ∧
            (∀ j, x ⬝ᵥ b j ≤ β j)} :=
    polyhedralConvexSet_solutionSet_linearEq_and_inequalities n m m a α b β
  simpa [hset] using hpoly

/-- a tight constraint defines a face of a convex set. -/
private lemma isFace_of_tight_bound
    {n : ℕ} {C : Set (Fin n → ℝ)} {b : Fin n → ℝ} {β : ℝ}
    (hC : C ⊆ dotSublevel n b β) (hc : Convex ℝ C) :
    IsFace (𝕜 := ℝ) C (C ∩ {x : Fin n → ℝ | x ⬝ᵥ b = β}) := by
  refine ⟨hc, ?_⟩
  refine ⟨?_, ?_⟩
  · intro x hx
    exact hx.1
  · intro x hxC y hyC z hzCz hzseg
    have hxle : x ⬝ᵥ b ≤ β := by
      have hxmem : x ∈ dotSublevel n b β := hC hxC
      simpa using hxmem
    have hyle : y ⬝ᵥ b ≤ β := by
      have hymem : y ∈ dotSublevel n b β := hC hyC
      simpa using hymem
    have hzEq : z ⬝ᵥ b = β := hzCz.2
    rcases hzseg with ⟨a, b', ha, hb, hab, hzrepr⟩
    have hzdot :
        z ⬝ᵥ b = a * (x ⬝ᵥ b) + b' * (y ⬝ᵥ b) := by
      calc
        z ⬝ᵥ b = (a • x + b' • y) ⬝ᵥ b := by simpa [hzrepr]
        _ = (a • x) ⬝ᵥ b + (b' • y) ⬝ᵥ b := by
          simpa using (add_dotProduct (a • x) (b' • y) b)
        _ = a * (x ⬝ᵥ b) + b' * (y ⬝ᵥ b) := by
          simp [smul_dotProduct]
    have hcomb :
        a * (x ⬝ᵥ b) + b' * (y ⬝ᵥ b) = β := by
      simpa [hzdot] using hzEq
    have hle1 :
        a * (x ⬝ᵥ b) + b' * (y ⬝ᵥ b) ≤ a * (x ⬝ᵥ b) + b' * β := by
      have hyle' : b' * (y ⬝ᵥ b) ≤ b' * β := by
        exact mul_le_mul_of_nonneg_left hyle (le_of_lt hb)
      linarith
    have hle2 : β ≤ a * (x ⬝ᵥ b) + b' * β := by
      simpa [hcomb] using hle1
    have hle3 : a * β ≤ a * (x ⬝ᵥ b) := by
      have hbeta : β = a * β + b' * β := by
        calc
          β = 1 * β := by simp
          _ = (a + b') * β := by simpa [hab]
          _ = a * β + b' * β := by ring
      have hle2' : a * β + b' * β ≤ a * (x ⬝ᵥ b) + b' * β := by
        calc
          a * β + b' * β = β := by
            symm
            exact hbeta
          _ ≤ a * (x ⬝ᵥ b) + b' * β := hle2
      exact (add_le_add_iff_right (b' * β)).1 hle2'
    have hge : β ≤ x ⬝ᵥ b := by
      exact le_of_mul_le_mul_left hle3 ha
    have hxeq : x ⬝ᵥ b = β := le_antisymm hxle hge
    exact ⟨hxC, hxeq⟩

/-- a face lies in all tight constraints at a relative interior point. -/
private lemma face_subset_active
    {n : ℕ} {ι : Type*} [Fintype ι]
    {C F : Set (Fin n → ℝ)} (b : ι → Fin n → ℝ) (β : ι → ℝ)
    (hC : C = ⋂ i, dotSublevel n (b i) (β i))
    (hF : IsFace (𝕜 := ℝ) C F) {z : Fin n → ℝ}
    (hzri : z ∈ euclideanRelativeInterior_fin n F) (hzC : z ∈ C) :
    F ⊆ C ∩ ⋂ i ∈ {i : ι | z ⬝ᵥ b i = β i}, {x : Fin n → ℝ | x ⬝ᵥ b i = β i} := by
  intro x hxF
  have hxC : x ∈ C := hF.2.subset hxF
  refine ⟨hxC, ?_⟩
  refine Set.mem_iInter.2 ?_
  intro i
  refine Set.mem_iInter.2 ?_
  intro hi
  have hCi : C ⊆ dotSublevel n (b i) (β i) := by
    intro y hy
    have hy' : y ∈ ⋂ i, dotSublevel n (b i) (β i) := by
      simpa [hC] using hy
    exact (Set.mem_iInter.1 hy') i
  have hface_i :
      IsFace (𝕜 := ℝ) C (C ∩ {x : Fin n → ℝ | x ⬝ᵥ b i = β i}) :=
    isFace_of_tight_bound (hC := hCi) (hc := hF.1)
  have hzmem : z ∈ C ∩ {x : Fin n → ℝ | x ⬝ᵥ b i = β i} := by
    exact ⟨hzC, hi⟩
  have hri :
      (euclideanRelativeInterior_fin n F ∩
        (C ∩ {x : Fin n → ℝ | x ⬝ᵥ b i = β i})).Nonempty := by
    exact ⟨z, ⟨hzri, hzmem⟩⟩
  have hsubset :
      F ⊆ C ∩ {x : Fin n → ℝ | x ⬝ᵥ b i = β i} :=
    subset_of_isFace_of_convex_of_euclideanRelativeInterior_fin_inter
      (C := C) (C' := C ∩ {x : Fin n → ℝ | x ⬝ᵥ b i = β i}) (D := F) hface_i
      hF.2.subset hri
  have hxmem : x ∈ C ∩ {x : Fin n → ℝ | x ⬝ᵥ b i = β i} := hsubset hxF
  exact hxmem.2

/-- a relative-interior point lies in the set. -/
private lemma mem_of_mem_relativeInterior
    {n : ℕ} {C : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ euclideanRelativeInterior_fin n C) : x ∈ C := by
  classical
  let e := (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ))
  have hxE :
      e.symm x ∈ euclideanRelativeInterior n (e.symm '' C) :=
    (mem_euclideanRelativeInterior_fin_iff (n := n) (C := C) (x := x)).1 hx
  have hxE' : e.symm x ∈ e.symm '' C :=
    (euclideanRelativeInterior_subset_closure n (e.symm '' C)).1 hxE
  rcases hxE' with ⟨y, hy, hyEq⟩
  have hxy : y = x := by
    exact e.symm.injective hyEq
  simpa [hxy] using hy

/-- an active-constraint intersection has a relative-interior point whenever the base point lies in the set. -/
private lemma mem_relativeInterior_active
    {n : ℕ} {ι : Type*} [Fintype ι]
    {C : Set (Fin n → ℝ)} (b : ι → Fin n → ℝ) (β : ι → ℝ)
    (hC : C = ⋂ i, dotSublevel n (b i) (β i))
    {z : Fin n → ℝ} (hzC : z ∈ C) :
    z ∈ euclideanRelativeInterior_fin n
      (C ∩ ⋂ i ∈ {i : ι | z ⬝ᵥ b i = β i}, {x : Fin n → ℝ | x ⬝ᵥ b i = β i}) := by
  classical
  let A : Set ι := {i : ι | z ⬝ᵥ b i = β i}
  let D : Set (Fin n → ℝ) :=
    C ∩ ⋂ i ∈ A, {x : Fin n → ℝ | x ⬝ᵥ b i = β i}
  let e := (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ))
  have hzD : z ∈ D := by
    refine ⟨hzC, ?_⟩
    refine Set.mem_iInter.2 ?_
    intro i
    refine Set.mem_iInter.2 ?_
    intro hi
    simpa [A] using hi
  have hzD' : e.symm z ∈ e.symm '' D := ⟨z, hzD, rfl⟩
  have hz_aff :
      e.symm z ∈ (affineSpan ℝ (e.symm '' D) : Set (EuclideanSpace ℝ (Fin n))) :=
    subset_affineSpan (k := ℝ) (s := e.symm '' D) hzD'
  have hAffEq :
      ∀ i ∈ A, ∀ y,
        y ∈ affineSpan ℝ (e.symm '' D) → (e y) ⬝ᵥ b i = β i := by
    intro i hiA y hy
    refine affineSpan_induction (k := ℝ) (s := e.symm '' D) (x := y) hy ?_ ?_
    · intro y hyD
      rcases hyD with ⟨x, hxD, rfl⟩
      have hxD' : x ∈ ⋂ i ∈ A, {x : Fin n → ℝ | x ⬝ᵥ b i = β i} := hxD.2
      have hxD_i : x ∈ {x : Fin n → ℝ | x ⬝ᵥ b i = β i} := by
        have hxD_i' := (Set.mem_iInter.1 hxD') i
        have hxD_i'' := (Set.mem_iInter.1 hxD_i') hiA
        exact hxD_i''
      simpa using hxD_i
    · intro c u v w hu hv hw
      have hcalc :
          (e (c • (u -ᵥ v) +ᵥ w)) ⬝ᵥ b i =
            c * ((e u) ⬝ᵥ b i - (e v) ⬝ᵥ b i) + (e w) ⬝ᵥ b i := by
        calc
          (e (c • (u -ᵥ v) +ᵥ w)) ⬝ᵥ b i
              = (c • (e u - e v) + e w) ⬝ᵥ b i := by
                have hmap :
                    e (c • (u -ᵥ v) +ᵥ w) = c • (e u - e v) + e w := by
                  calc
                    e (c • (u -ᵥ v) +ᵥ w) =
                        e (c • (u - v) + w) := by
                          simp [vsub_eq_sub, vadd_eq_add]
                    _ = c • e (u - v) + e w := by
                          simp [map_add, map_smul]
                    _ = c • (e u - e v) + e w := by
                          simp [map_sub]
                simpa [hmap]
          _ = (c • (e u - e v)) ⬝ᵥ b i + (e w) ⬝ᵥ b i := by
                simpa using (add_dotProduct (c • (e u - e v)) (e w) (b i))
          _ = c * ((e u - e v) ⬝ᵥ b i) + (e w) ⬝ᵥ b i := by
                simp [smul_dotProduct]
          _ = c * ((e u) ⬝ᵥ b i - (e v) ⬝ᵥ b i) + (e w) ⬝ᵥ b i := by
                simp [sub_dotProduct]
      calc
        (e (c • (u -ᵥ v) +ᵥ w)) ⬝ᵥ b i
            = c * ((e u) ⬝ᵥ b i - (e v) ⬝ᵥ b i) + (e w) ⬝ᵥ b i := hcalc
        _ = c * (β i - β i) + β i := by
              simp [hu, hv, hw]
        _ = β i := by ring
  have hzriD :
      e.symm z ∈ euclideanRelativeInterior n (e.symm '' D) := by
    have hUopen :
        ∀ i : ι,
          IsOpen
            (if h : z ⬝ᵥ b i = β i then Set.univ
            else {y : EuclideanSpace ℝ (Fin n) | (e y) ⬝ᵥ b i < β i}) := by
      intro i
      by_cases h : z ⬝ᵥ b i = β i
      · simp [h]
      ·
        have hcont : Continuous fun y : EuclideanSpace ℝ (Fin n) => (e y) ⬝ᵥ b i := by
          simpa using
            (e.continuous.dotProduct
              (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin n) => b i))
        have hopen :
            IsOpen {y : EuclideanSpace ℝ (Fin n) | (e y) ⬝ᵥ b i < β i} := by
          simpa [Set.preimage, Set.mem_Iio] using (isOpen_Iio.preimage hcont)
        simpa [h] using hopen
    let U : Set (EuclideanSpace ℝ (Fin n)) :=
      ⋂ i : ι,
        (if h : z ⬝ᵥ b i = β i then Set.univ
        else {y : EuclideanSpace ℝ (Fin n) | (e y) ⬝ᵥ b i < β i})
    have hUopen' : IsOpen U := by
      refine isOpen_iInter_of_finite ?_
      intro i
      simpa [U] using hUopen i
    have hy0U : e.symm z ∈ U := by
      refine Set.mem_iInter.2 ?_
      intro i
      by_cases h : z ⬝ᵥ b i = β i
      · simp [U, h]
      ·
        have hzle : z ⬝ᵥ b i ≤ β i := by
          have hzC' : z ∈ ⋂ i, dotSublevel n (b i) (β i) := by
            simpa [hC] using hzC
          have hzCi : z ∈ dotSublevel n (b i) (β i) := (Set.mem_iInter.1 hzC') i
          simpa using hzCi
        have hzlt : z ⬝ᵥ b i < β i := lt_of_le_of_ne hzle h
        have : (e (e.symm z)) ⬝ᵥ b i < β i := by simpa using hzlt
        simpa [U, h] using this
    have hUmem := IsOpen.mem_nhds hUopen' hy0U
    rcases Metric.mem_nhds_iff.mp hUmem with ⟨ε, hε, hball⟩
    let ε2 : ℝ := ε / 2
    have hε2 : 0 < ε2 := by
      dsimp [ε2]
      linarith
    have hball' : Metric.closedBall (e.symm z) ε2 ⊆ U := by
      intro y hy
      have hy' : y ∈ Metric.ball (e.symm z) ε := by
        have hlt : ε2 < ε := by
          dsimp [ε2]
          linarith
        exact (Metric.closedBall_subset_ball hlt) hy
      exact hball hy'
    refine ⟨hz_aff, ε2, hε2, ?_⟩
    intro y hy
    rcases hy with ⟨hyball, hyAff⟩
    have hyU : y ∈ U := by
      have hyball' : y ∈ Metric.closedBall (e.symm z) ε2 := by
        have hball_eq :
            (fun y => e.symm z + y) '' (ε2 • euclideanUnitBall n) =
              Metric.closedBall (e.symm z) ε2 := by
          have hnorm :
              {y | ‖y‖ ≤ ε2} = ε2 • euclideanUnitBall n :=
            euclidean_normBall_eq_smul_unitBall n ε2 (le_of_lt hε2)
          have hclosed :
              Set.image (fun y => e.symm z + y) {y | ‖y‖ ≤ ε2} =
                Metric.closedBall (e.symm z) ε2 := by
            simpa [Metric.closedBall] using
              (euclidean_closedBall_eq_translate_left n (e.symm z) ε2).symm
          calc
            (fun y => e.symm z + y) '' (ε2 • euclideanUnitBall n) =
                (fun y => e.symm z + y) '' {y | ‖y‖ ≤ ε2} := by
                  simp [hnorm]
            _ = Metric.closedBall (e.symm z) ε2 := hclosed
        simpa [hball_eq] using hyball
      exact hball' hyball'
    let x : Fin n → ℝ := e y
    have hxC : x ∈ C := by
      have hx' : x ∈ ⋂ i, dotSublevel n (b i) (β i) := by
        refine Set.mem_iInter.2 ?_
        intro i
        by_cases hiA : i ∈ A
        ·
          have hEq : (e y) ⬝ᵥ b i = β i := hAffEq i hiA y hyAff
          have hle : (e y) ⬝ᵥ b i ≤ β i := le_of_eq hEq
          simpa [x] using hle
        ·
          have hyUi : y ∈
              (if h : z ⬝ᵥ b i = β i then Set.univ
              else {y : EuclideanSpace ℝ (Fin n) | (e y) ⬝ᵥ b i < β i}) := by
            have hyU' := Set.mem_iInter.1 hyU i
            simpa [U] using hyU'
          have hlt : (e y) ⬝ᵥ b i < β i := by
            have hneq : z ⬝ᵥ b i ≠ β i := by
              intro hEq
              exact hiA (by simpa [A] using hEq)
            simpa [hneq] using hyUi
          have hle : (e y) ⬝ᵥ b i ≤ β i := le_of_lt hlt
          simpa [x] using hle
      simpa [hC, x] using hx'
    have hxEq : x ∈ ⋂ i ∈ A, {x : Fin n → ℝ | x ⬝ᵥ b i = β i} := by
      refine Set.mem_iInter.2 ?_
      intro i
      refine Set.mem_iInter.2 ?_
      intro hiA
      have hEq : (e y) ⬝ᵥ b i = β i := hAffEq i hiA y hyAff
      simpa [x] using hEq
    refine ⟨x, ⟨hxC, hxEq⟩, ?_⟩
    simp [x]
  have hzriD' :
      z ∈ euclideanRelativeInterior_fin n D :=
    (mem_euclideanRelativeInterior_fin_iff (n := n) (C := D) (x := z)).2 hzriD
  simpa [D, A] using hzriD'

/-- the active-constraint intersection has the given relative interior point. -/
private lemma mem_relativeInterior_active_of_face
    {n : ℕ} {ι : Type*} [Fintype ι]
    {C F : Set (Fin n → ℝ)} (b : ι → Fin n → ℝ) (β : ι → ℝ)
    (hC : C = ⋂ i, dotSublevel n (b i) (β i))
    (hF : IsFace (𝕜 := ℝ) C F) {z : Fin n → ℝ}
    (hzri : z ∈ euclideanRelativeInterior_fin n F) (hzC : z ∈ C) :
    z ∈ euclideanRelativeInterior_fin n
      (C ∩ ⋂ i ∈ {i : ι | z ⬝ᵥ b i = β i}, {x : Fin n → ℝ | x ⬝ᵥ b i = β i}) := by
  simpa using
    (mem_relativeInterior_active
      (n := n) (C := C) (b := b) (β := β) hC hzC)

/-- a face equals the intersection of its tight constraints at a
relative-interior point. -/
private lemma active_subset_face
    {n : ℕ} {ι : Type*} [Fintype ι]
    {C F : Set (Fin n → ℝ)} (b : ι → Fin n → ℝ) (β : ι → ℝ)
    (hC : C = ⋂ i, dotSublevel n (b i) (β i))
    (hF : IsFace (𝕜 := ℝ) C F) {z : Fin n → ℝ}
    (hzri : z ∈ euclideanRelativeInterior_fin n F) (hzC : z ∈ C) :
    C ∩ ⋂ i ∈ {i : ι | z ⬝ᵥ b i = β i}, {x : Fin n → ℝ | x ⬝ᵥ b i = β i} ⊆ F := by
  classical
  let D : Set (Fin n → ℝ) :=
    C ∩ ⋂ i ∈ {i : ι | z ⬝ᵥ b i = β i}, {x : Fin n → ℝ | x ⬝ᵥ b i = β i}
  have hDsubset : D ⊆ C := by
    intro x hx
    exact hx.1
  have hzF : z ∈ F :=
    mem_of_mem_relativeInterior
      (n := n) (C := F) (x := z) hzri
  have hzriD : z ∈ euclideanRelativeInterior_fin n D := by
    simpa [D] using
      (mem_relativeInterior_active_of_face
        (n := n) (C := C) (F := F) (b := b) (β := β) hC hF hzri hzC)
  have hri :
      (euclideanRelativeInterior_fin n D ∩ F).Nonempty := by
    refine ⟨z, ?_⟩
    refine ⟨hzriD, hzF⟩
  have hsubset :
      D ⊆ F :=
    subset_of_isFace_of_convex_of_euclideanRelativeInterior_fin_inter
      (C := C) (C' := F) (D := D) hF hDsubset hri
  intro x hx
  have hxD : x ∈ D := hx
  exact hsubset hxD

/-- Every face of a polyhedral convex set is itself a polyhedral convex set. -/
theorem polyhedralConvexSet_face
    (n : ℕ) (C F : Set (Fin n → ℝ)) :
    IsPolyhedralConvexSet n C →
      IsFace (𝕜 := ℝ) C F →
        Convex ℝ F →
        IsPolyhedralConvexSet n F := by
  intro hpoly hface hconvF
  by_cases hFempty : F = ∅
  · simpa [hFempty] using polyhedral_empty n
  ·
    have hFne : F.Nonempty := Set.nonempty_iff_ne_empty.2 hFempty
    rcases
      exists_mem_relativeInterior
        (hconvF := hconvF) hFne with ⟨z, hzri⟩
    have hzF : z ∈ F :=
      mem_of_mem_relativeInterior
        (n := n) (C := F) hzri
    have hzC : z ∈ C := hface.2.subset hzF
    rcases (isPolyhedralConvexSet_iff_exists_finite_halfspaces n C).1 hpoly with ⟨m, b, β, hC⟩
    let A : Set (Fin m) := {i : Fin m | z ⬝ᵥ b i = β i}
    have hsubset :
        F ⊆ C ∩ ⋂ i ∈ A, {x : Fin n → ℝ | x ⬝ᵥ b i = β i} := by
      simpa [A] using
        (face_subset_active
          (n := n) (C := C) (F := F) (b := b) (β := β) hC hface hzri hzC)
    have hsuperset :
        C ∩ ⋂ i ∈ A, {x : Fin n → ℝ | x ⬝ᵥ b i = β i} ⊆ F := by
      simpa [A] using
        (active_subset_face
          (n := n) (C := C) (F := F) (b := b) (β := β) hC hface hzri hzC)
    have hEqF :
        F = C ∩ ⋂ i ∈ A, {x : Fin n → ℝ | x ⬝ᵥ b i = β i} :=
      Set.Subset.antisymm hsubset hsuperset
    have hpolyActive :
        IsPolyhedralConvexSet n
          ((⋂ j : Fin m, dotSublevel n (b j) (β j)) ∩
            ⋂ i ∈ A, {x : Fin n → ℝ | x ⬝ᵥ b i = β i}) := by
      exact
        isPolyhedral_active_intersection
          (n := n) (m := m) b β A
    have hpolyF :
        IsPolyhedralConvexSet n
          (C ∩ ⋂ i ∈ A, {x : Fin n → ℝ | x ⬝ᵥ b i = β i}) := by
      simpa [hC] using hpolyActive
    simpa [hEqF] using hpolyF

/-- faces of a finite intersection of half-spaces are finite. -/
lemma finite_faces_of_iInter
    {n : ℕ} {ι : Type*} [Fintype ι]
    {C : Set (Fin n → ℝ)} (b : ι → Fin n → ℝ) (β : ι → ℝ)
    (hC : C = ⋂ i, dotSublevel n (b i) (β i)) :
    {F : Set (Fin n → ℝ) | IsFace (𝕜 := ℝ) C F}.Finite := by
  classical
  let activeFinset : (Fin n → ℝ) → Finset ι :=
    fun z => Finset.univ.filter (fun i => z ⬝ᵥ b i = β i)
  let cell : Finset ι → Set (Fin n → ℝ) :=
    fun s => C ∩ ⋂ i ∈ (s : Set ι), {x : Fin n → ℝ | x ⬝ᵥ b i = β i}
  let g : Finset (Finset ι) → Set (Fin n → ℝ) := fun s => ⋃ t ∈ s, cell t
  have hfaces_subset :
      {F : Set (Fin n → ℝ) | IsFace (𝕜 := ℝ) C F} ⊆ Set.range g := by
    intro F hF
    let S : Set (Finset ι) := (fun z => activeFinset z) '' F
    have hSfinite : S.Finite := by
      have hfin_univ : (Set.univ : Set (Finset ι)).Finite := by
        simpa using (Set.finite_univ : (Set.univ : Set (Finset ι)).Finite)
      exact hfin_univ.subset (by intro t ht; exact Set.mem_univ t)
    rcases hSfinite.exists_finset_coe with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have hsubset1 : F ⊆ g s := by
      intro z hzF
      have hzC : z ∈ C := hF.2.subset hzF
      have hzcell : z ∈ cell (activeFinset z) := by
        refine ⟨hzC, ?_⟩
        refine Set.mem_iInter.2 ?_
        intro i
        refine Set.mem_iInter.2 ?_
        intro hi
        have hi' : i ∈ activeFinset z := by
          simpa using hi
        have hi'' := Finset.mem_filter.1 hi'
        have hiEq : z ⬝ᵥ b i = β i := hi''.2
        simpa using hiEq
      have hmemS : activeFinset z ∈ S := ⟨z, hzF, rfl⟩
      have hmems : activeFinset z ∈ s := by
        have : activeFinset z ∈ (↑s : Set (Finset ι)) := by
          simpa [hs] using hmemS
        simpa using this
      refine Set.mem_iUnion.2 ?_
      refine ⟨activeFinset z, ?_⟩
      refine Set.mem_iUnion.2 ?_
      exact ⟨hmems, hzcell⟩
    have hsubset2 : g s ⊆ F := by
      intro x hx
      rcases Set.mem_iUnion.1 hx with ⟨t, hx⟩
      rcases Set.mem_iUnion.1 hx with ⟨hts, hxt⟩
      have hts' : t ∈ S := by
        have : t ∈ (↑s : Set (Finset ι)) := by
          simpa using hts
        simpa [hs] using this
      rcases hts' with ⟨z, hzF, rfl⟩
      have hzC : z ∈ C := hF.2.subset hzF
      have hset :
          ((activeFinset z : Finset ι) : Set ι) = {i : ι | z ⬝ᵥ b i = β i} := by
        ext i
        simp [activeFinset]
      have hcell :
          cell (activeFinset z) =
            C ∩ ⋂ i ∈ {i : ι | z ⬝ᵥ b i = β i},
              {x : Fin n → ℝ | x ⬝ᵥ b i = β i} := by
        ext x
        constructor
        · intro hx
          rcases hx with ⟨hxC, hxI⟩
          refine ⟨hxC, ?_⟩
          refine Set.mem_iInter.2 ?_
          intro i
          refine Set.mem_iInter.2 ?_
          intro hi
          have hi' : i ∈ (activeFinset z : Set ι) := by
            simpa [hset] using hi
          have hi'' : i ∈ activeFinset z := by
            simpa using hi'
          have hxI' := (Set.mem_iInter.1 hxI) i
          have hxI'' := (Set.mem_iInter.1 hxI') hi''
          simpa using hxI''
        · intro hx
          rcases hx with ⟨hxC, hxI⟩
          refine ⟨hxC, ?_⟩
          refine Set.mem_iInter.2 ?_
          intro i
          refine Set.mem_iInter.2 ?_
          intro hi
          have hi' : z ⬝ᵥ b i = β i := by
            have hi'' : i ∈ activeFinset z := by
              simpa using hi
            have hi''' := Finset.mem_filter.1 hi''
            exact hi'''.2
          have hxI' := (Set.mem_iInter.1 hxI) i
          have hxI'' := (Set.mem_iInter.1 hxI') hi'
          simpa using hxI''
      have hzri :
          z ∈ euclideanRelativeInterior_fin n (cell (activeFinset z)) := by
        have hzri' :
            z ∈ euclideanRelativeInterior_fin n
              (C ∩ ⋂ i ∈ {i : ι | z ⬝ᵥ b i = β i},
                {x : Fin n → ℝ | x ⬝ᵥ b i = β i}) := by
          exact
            mem_relativeInterior_active
              (n := n) (C := C) (b := b) (β := β) hC hzC
        simpa [hcell] using hzri'
      have hDsubset : cell (activeFinset z) ⊆ C := by
        intro y hy
        exact hy.1
      have hri :
          (euclideanRelativeInterior_fin n (cell (activeFinset z)) ∩ F).Nonempty := by
        refine ⟨z, ?_⟩
        refine ⟨hzri, hzF⟩
      have hsubset :
          cell (activeFinset z) ⊆ F :=
        subset_of_isFace_of_convex_of_euclideanRelativeInterior_fin_inter
          (C := C) (C' := F) (D := cell (activeFinset z)) hF hDsubset hri
      exact hsubset hxt
    exact Set.Subset.antisymm hsubset2 hsubset1
  have hfinite : (Set.range g).Finite := Set.finite_range g
  exact hfinite.subset hfaces_subset

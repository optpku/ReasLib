/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.StableSetCycleBounds
public import ReasLib.Optimization.IntegerProgramming.StableSetPolytope
public import ReasLib.Analysis.Convex.Polyhedral
public import ReasLib.LinearAlgebra.Pi
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Facets of stable-set polytopes on vertex supports

A clique inequality defines a facet of the stable-set polytope exactly when
the clique is maximal. On the face obtained by setting coordinates outside an
odd cycle to zero, the cycle inequality defines a facet exactly when the cycle
is chordless. An induced odd antihole also gives a facet on its support, with
right-hand side two. Setting a single vertex coordinate to zero gives a facet
of the full polytope.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapters 3 and 7.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

variable {V : Type} (G : SimpleGraph V)

/-- The equality face of `(stableSetPolytope G)` cut out by the clique inequality on `K`. -/
noncomputable abbrev SimpleGraph.cliqueFace [Fintype V] (G : SimpleGraph V) (K : Finset V) : Set (V → ℝ) :=
  {x | x ∈ (stableSetPolytope G) ∧ K.sum x = 1}

/-- Membership in `SimpleGraph.cliqueFace G K` means belonging to `(stableSetPolytope G)` and satisfying the clique
equation on `K`. -/
theorem SimpleGraph.mem_cliqueFace_iff [Fintype V]
    (G : SimpleGraph V) (K : Finset V) (x : V → ℝ) :
    x ∈ SimpleGraph.cliqueFace G K ↔ x ∈ (stableSetPolytope G) ∧ K.sum x = 1 := by
  classical
  rfl

/-- The equality face cut out on the support restriction of `(stableSetPolytope G)` by the odd-cycle
inequality attached to `C`. -/
noncomputable abbrev SimpleGraph.oddCycleFace [Fintype V]
    (G : SimpleGraph V) (C : CycleSupport V) : Set (V → ℝ) :=
  {x |
    x ∈ (stableSetPolytope G) ∩ zero_outside C.vertexFinset ∧
      C.vertexFinset.sum x = odd_cycle_inequality_rhs C}

/-- Membership in `SimpleGraph.oddCycleFace G C` means belonging to the support restriction of `(stableSetPolytope G)` and
satisfying the odd-cycle equality on `C.vertexFinset`. -/
theorem SimpleGraph.mem_oddCycleFace_iff [Fintype V]
    (G : SimpleGraph V) (C : CycleSupport V) (x : V → ℝ) :
    x ∈ SimpleGraph.oddCycleFace G C ↔
      x ∈ (stableSetPolytope G) ∩ zero_outside C.vertexFinset ∧
        C.vertexFinset.sum x = odd_cycle_inequality_rhs C := by
  classical
  rfl

/-- The equality face cut out on the support restriction of `(stableSetPolytope G)` by the antihole
inequality attached to `H`. -/
noncomputable abbrev SimpleGraph.antiholeFace [Fintype V]
    (G : SimpleGraph V) (H : AntiholeSupport V) : Set (V → ℝ) :=
  {x | x ∈ (stableSetPolytope G) ∩ zero_outside H.vertexFinset ∧ H.vertexFinset.sum x = 2}

/-- Membership in `SimpleGraph.antiholeFace G H` means belonging to the support restriction of `(stableSetPolytope G)` and
satisfying the antihole equality on `H.vertexFinset`. -/
theorem SimpleGraph.mem_antiholeFace_iff [Fintype V]
    (G : SimpleGraph V) (H : AntiholeSupport V) (x : V → ℝ) :
    x ∈ SimpleGraph.antiholeFace G H ↔
      x ∈ (stableSetPolytope G) ∩ zero_outside H.vertexFinset ∧
        H.vertexFinset.sum x = 2 := by
  classical
  rfl

/-- The coordinate-zero equality face of `(stableSetPolytope G)` at the vertex `v`.
-/
noncomputable abbrev SimpleGraph.coordinateZeroFace [Fintype V]
    (G : SimpleGraph V) (v : V) : Set (V → ℝ) :=
  {x | x ∈ (stableSetPolytope G) ∧ x v = 0}

/-- Membership in `SimpleGraph.coordinateZeroFace G v` means belonging to `(stableSetPolytope G)`
and vanishing at the coordinate `v`. -/
theorem SimpleGraph.mem_coordinateZeroFace_iff [Fintype V]
    (G : SimpleGraph V) (v : V) (x : V → ℝ) :
    x ∈ SimpleGraph.coordinateZeroFace G v ↔ x ∈ (stableSetPolytope G) ∧ x v = 0 := by
  classical
  rfl

section CliqueFacetHelpers

variable [Fintype V]

open scoped Classical in
/-- `0` together with the coordinate unit vectors is affinely
independent in `ℝ^V`. -/
private lemma affineIndependentNoneOrSingle :
    AffineIndependent ℝ
      (fun o : Option V ↦ Option.elim o (0 : V → ℝ) (fun v ↦ Pi.single v 1)) := by
  classical
  let p : Option V → V → ℝ :=
    fun o ↦ Option.elim o (0 : V → ℝ) (fun v ↦ Pi.single v 1)
  let e : {o : Option V // o ≠ none} → V := fun o ↦
    match o with
    | ⟨none, hnone⟩ => False.elim (hnone rfl)
    | ⟨some v, _⟩ => v
  have he_injective : Function.Injective e := by
    intro a b hab
    rcases a with ⟨oa, hoa⟩
    rcases b with ⟨ob, hob⟩
    cases oa with
    | none => exact False.elim (hoa rfl)
    | some va =>
        cases ob with
        | none => exact False.elim (hob rfl)
        | some vb =>
            simp only [ne_eq] at hab
            subst hab
            rfl
  -- Affine independence reduces to linear independence of the standard basis.
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p none]
  have hvsub :
      (fun i : {o : Option V // o ≠ none} ↦ (p i -ᵥ p none : V → ℝ)) =
        fun i : {o : Option V // o ≠ none} ↦ Pi.single (e i) 1 := by
    funext i
    rcases i with ⟨o, ho⟩
    cases o with
    | none => exact False.elim (ho rfl)
    | some v =>
        simp [p, e, vsub_eq_sub]
  rw [hvsub]
  exact (Pi.linearIndependent_single_one V ℝ).comp e he_injective

/-- A nonzero linear functional on `ℝ^V` has codimension-one kernel. -/
private lemma finrankKerEqCardSubOne {L : (V → ℝ) →ₗ[ℝ] ℝ}
    (hL : L ≠ 0) :
    Module.finrank ℝ (LinearMap.ker L) = Fintype.card V - 1 := by
  classical
  let f : Module.Dual ℝ (V → ℝ) := L
  have hf : f ≠ 0 := by
    simpa [f] using hL
  have hker_add_one :
      Module.finrank ℝ (LinearMap.ker L) + 1 = Fintype.card V := by
    simpa [f, Module.finrank_fintype_fun_eq_card] using
      Module.Dual.finrank_ker_add_one_of_ne_zero (f := f) hf
  exact Nat.eq_sub_of_add_eq hker_add_one

/-- The coefficient vector `c` defines the dot-product functional
`x ↦ c ⬝ᵥ x`. -/
private def stableSetDotProductLinearMap (c : V → ℝ) : (V → ℝ) →ₗ[ℝ] ℝ :=
  dotProductBilin ℝ ℝ c

/-- `stableSetDotProductLinearMap c` evaluates as `c ⬝ᵥ x`. -/
private lemma stableSetDotProductLinearMap_apply (c x : V → ℝ) :
    stableSetDotProductLinearMap c x = c ⬝ᵥ x := by
  classical
  -- The linear map was defined coordinatewise as the dot product with `c`.
  simp only [stableSetDotProductLinearMap, dotProductBilin_apply_apply]

/-- The dot-product functional is the coefficient-weighted sum of coordinate projections. -/
private lemma stableSetDotProductLinearMap_eq_sum (c : V → ℝ) :
    stableSetDotProductLinearMap c = ∑ v, c v • LinearMap.proj v := by
  ext x
  simp [stableSetDotProductLinearMap_apply, dotProduct, LinearMap.sum_apply]

/-- A nonempty valid equality slice is exposed. -/
private lemma equalitySetIsExposed
    {P : Set (V → ℝ)} {c x₀ : V → ℝ} {δ : ℝ}
    (hvalid : ∀ ⦃x : V → ℝ⦄, x ∈ P → c ⬝ᵥ x ≤ δ)
    (hx₀ : x₀ ∈ P)
    (hx₀_eq : c ⬝ᵥ x₀ = δ) :
    IsExposed ℝ P {x : V → ℝ | x ∈ P ∧ c ⬝ᵥ x = δ} := by
  classical
  have hvalid' : ∀ ⦃x : V → ℝ⦄, x ∈ P → stableSetDotProductLinearMap c x ≤ δ := by
    intro x hx
    simpa [stableSetDotProductLinearMap_apply] using hvalid hx
  have hEq :
      {x : V → ℝ | x ∈ P ∧ c ⬝ᵥ x = δ} =
        (⟨stableSetDotProductLinearMap c,
          (stableSetDotProductLinearMap c).continuous_of_finiteDimensional⟩ :
          (V → ℝ) →L[ℝ] ℝ).toExposed P := by
    ext x
    constructor
    · rintro ⟨hxP, hxEq⟩
      refine ⟨hxP, fun y hyP ↦ ?_⟩
      calc
        stableSetDotProductLinearMap c y ≤ δ := hvalid' hyP
        _ = stableSetDotProductLinearMap c x := by
              simpa [stableSetDotProductLinearMap_apply] using hxEq.symm
    · intro hx
      refine ⟨hx.1, ?_⟩
      have hx₀_le :
          stableSetDotProductLinearMap c x₀ ≤ stableSetDotProductLinearMap c x :=
        hx.2 x₀ hx₀
      have hx_le :
          stableSetDotProductLinearMap c x ≤ stableSetDotProductLinearMap c x₀ := by
        simpa [stableSetDotProductLinearMap_apply, hx₀_eq] using hvalid' hx.1
      -- The exposing functional is constant on the equality slice.
      have hmap_eq :
          stableSetDotProductLinearMap c x = stableSetDotProductLinearMap c x₀ :=
        le_antisymm hx_le hx₀_le
      simpa [stableSetDotProductLinearMap_apply, hx₀_eq] using hmap_eq
  rw [hEq]
  exact ContinuousLinearMap.toExposed.isExposed

/-- The direction of a tight equality slice lies in the kernel of its
defining linear functional. -/
private lemma equalitySetDirectionLeKer
    {P : Set (V → ℝ)} {c x₀ : V → ℝ} {δ : ℝ}
    (hx₀_eq : c ⬝ᵥ x₀ = δ) :
    (affineSpan ℝ {x : V → ℝ | x ∈ P ∧ c ⬝ᵥ x = δ}).direction ≤
      LinearMap.ker (stableSetDotProductLinearMap c) := by
  classical
  let F : Set (V → ℝ) := {x : V → ℝ | x ∈ P ∧ c ⬝ᵥ x = δ}
  let H : AffineSubspace ℝ (V → ℝ) :=
    AffineSubspace.mk' x₀ (LinearMap.ker (stableSetDotProductLinearMap c))
  have hF_le_H : F ⊆ H := by
    intro x hx
    change x ∈ H
    rw [AffineSubspace.mem_mk']
    refine LinearMap.mem_ker.2 ?_
    rcases hx with ⟨-, hx_eq⟩
    simp [stableSetDotProductLinearMap_apply, vsub_eq_sub, hx_eq, hx₀_eq]
  have h_aff_le : affineSpan ℝ F ≤ H := (affineSpan_le).2 hF_le_H
  -- Passing to directions identifies the ambient affine subspace with the kernel.
  simpa [H] using
    (AffineSubspace.direction_le h_aff_le :
      (affineSpan ℝ F).direction ≤ H.direction)

/-- Every point of `(stableSetPolytope G)` has nonnegative coordinates. -/
private lemma coordinateNonneg_on_stableSetPolytope (v : V) {x : V → ℝ}
    (hx : x ∈ (stableSetPolytope G)) :
    0 ≤ x v := by
  classical
  have hvalid :
      (-Pi.single v (1 : ℝ) : V → ℝ) ⬝ᵥ x ≤ 0 :=
    dotProduct_le_of_mem_stableSetPolytope (G := G)
      (c := -Pi.single v (1 : ℝ)) (δ := 0)
      (hvertex := by
        intro s hs
        by_cases hv : v ∈ s
        · simp [stableSetIndicator, hv, dotProduct]
        · simp [stableSetIndicator, hv, dotProduct]) hx
  simpa [dotProduct, Pi.single_apply] using hvalid

/-- `cliqueLinearMap K` is the linear functional `x ↦ ∑_{u ∈ K} x u`. -/
private def cliqueLinearMap (K : Finset V) : (V → ℝ) →ₗ[ℝ] ℝ :=
  ∑ u ∈ K, LinearMap.proj u

/-- `cliqueLinearMap K` evaluates as `K.sum x`. -/
private lemma cliqueLinearMap_apply (K : Finset V) (x : V → ℝ) :
    cliqueLinearMap K x = K.sum x := by
  classical
  -- The clique functional is the coordinate sum over `K`.
  simp [cliqueLinearMap]

/-- A stable set meets a clique in at most one vertex. -/
private lemma clique_sum_stableSetIndicator_le_one
    {K s : Finset V} (hK : G.IsClique K) (hs : G.IsIndepSet s) :
    K.sum (fun v ↦ stableSetIndicator s v) ≤ 1 := by
  classical
  have hsum :
      K.sum (fun v ↦ stableSetIndicator s v) = ((K.filter fun v ↦ v ∈ s).card : ℝ) := by
    -- Summing the `0/1` coordinates counts the clique vertices that lie in `s`.
    simp [stableSetIndicator, Finset.filter_mem_eq_inter]
  have hcard : (K.filter fun v ↦ v ∈ s).card ≤ 1 := by
    -- Two distinct vertices in the intersection would be both adjacent and nonadjacent.
    refine Finset.card_le_one_iff.2 ?_
    intro a b ha hb
    by_contra hab
    have haK : a ∈ K := (Finset.mem_filter.mp ha).1
    have hbK : b ∈ K := (Finset.mem_filter.mp hb).1
    have has : a ∈ s := (Finset.mem_filter.mp ha).2
    have hbs : b ∈ s := (Finset.mem_filter.mp hb).2
    exact (hs has hbs hab) (hK haK hbK hab)
  rw [hsum]
  exact_mod_cast hcard

/-- Every vertex outside a maximal clique has a nonneighbor inside that
clique. -/
private lemma maximalCliqueExistsNonadjacentMem
    {K : Finset V} {v : V} (hK : Maximal G.IsClique K) (hv : v ∉ K) :
    ∃ w ∈ K, ¬ G.Adj v w := by
  classical
  by_contra h
  have hclique : G.IsClique K := hK.prop
  have hv_adj : ∀ w ∈ K, G.Adj v w := by
    intro w hw
    by_contra hvw
    exact h ⟨w, hw, hvw⟩
  have hinsert : G.IsClique (insert v (↑K : Set V)) := by
    rw [SimpleGraph.isClique_insert_of_notMem]
    · exact ⟨hclique, fun w hw ↦ hv_adj w hw⟩
    · simpa using hv
  exact hv (hK.mem_of_prop_insert hinsert)

open scoped Classical in
/-- The stable-set witness family attached to a maximal clique is
linearly independent. -/
private lemma cliqueWitnessLinearIndependent
    {K : Finset V} {W : V → Finset V}
    (h_singleton : ∀ v, v ∈ K → W v = {v})
    (h_mem : ∀ v, v ∉ K → v ∈ W v)
    (h_pair : ∀ v, v ∉ K → ∃ w ∈ K, W v = {v, w}) :
    LinearIndependent ℝ (fun v ↦ stableSetIndicator (W v)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum v hv
  have hOutside : ∀ u ∈ s, u ∉ K → g u = 0 := by
    intro u hu huK
    have hcoord : ∑ t ∈ s, g t • stableSetIndicator (W t) u = 0 := by
      -- Evaluate the dependence relation at the outside coordinate `u`.
      simpa [Finset.sum_apply, Pi.smul_apply] using congrFun hsum u
    have hrest : ∀ t ∈ s, t ≠ u → g t • stableSetIndicator (W t) u = 0 := by
      intro t ht htu
      by_cases htK : t ∈ K
      · -- Clique witnesses contribute only on their own coordinate.
        rw [h_singleton t htK]
        simp [stableSetIndicator, htu.symm]
      · -- A distinct outside witness contributes only on its own outside coordinate.
        obtain ⟨w, hwK, hpair⟩ := h_pair t htK
        have huw : u ≠ w := by
          intro huw
          exact huK (huw ▸ hwK)
        rw [hpair, stableSetIndicator_pair_of_ne (by
          intro htw
          exact htK (htw ▸ hwK))]
        simp [htu, huw]
    rw [Finset.sum_eq_single_of_mem u hu hrest] at hcoord
    have hself : stableSetIndicator (W u) u = 1 := by
      -- The witness for an outside vertex contains that vertex.
      rw [stableSetIndicator]
      exact ite_eq_left (h_mem u huK)
    simpa [hself] using hcoord
  by_cases hKv : v ∈ K
  · have hcoord : ∑ t ∈ s, g t • stableSetIndicator (W t) v = 0 := by
      -- Evaluate at the clique coordinate `v`.
      simpa [Finset.sum_apply, Pi.smul_apply] using congrFun hsum v
    have hrest : ∀ t ∈ s, t ≠ v → g t • stableSetIndicator (W t) v = 0 := by
      intro t ht htv
      by_cases htK : t ∈ K
      · rw [h_singleton t htK]
        simp [stableSetIndicator, htv.symm]
      · rw [hOutside t ht htK, zero_smul]
    rw [Finset.sum_eq_single_of_mem v hv hrest] at hcoord
    have hself : stableSetIndicator (W v) v = 1 := by
      -- The clique witness at `v` is exactly `{v}`.
      rw [h_singleton v hKv]
      simp [stableSetIndicator]
    simpa [hself] using hcoord
  · exact hOutside v hv hKv

/-- A maximal clique yields `|V|` affinely independent tight stable-set
witnesses for its clique face. -/
private theorem maximalCliqueWitnessFamily
    {K : Finset V} (hK : Maximal G.IsClique K) :
    ∃ W : V → Finset V,
      (∀ v, G.IsIndepSet (W v)) ∧
      (∀ v, K.sum (fun u ↦ stableSetIndicator (W v) u) = 1) ∧
      AffineIndependent ℝ (fun v ↦ stableSetIndicator (W v)) := by
  classical
  have hpartner :
      ∀ v, v ∉ K → ∃ w ∈ K, ¬ G.Adj v w := fun v hv ↦
        maximalCliqueExistsNonadjacentMem (G := G) hK hv
  choose partner partner_mem partner_nonadj using hpartner
  let witnessSets : V → Finset V := fun v ↦
    if hv : v ∈ K then {v} else {v, partner v hv}
  have hsingle : ∀ v, v ∈ K → witnessSets v = {v} := by
    intro v hv
    simp [witnessSets, hv]
  have hmem : ∀ v, v ∉ K → v ∈ witnessSets v := by
    intro v hv
    simp [witnessSets, hv]
  have hpair : ∀ v, v ∉ K → ∃ w ∈ K, witnessSets v = {v, w} := by
    intro v hv
    refine ⟨partner v hv, partner_mem v hv, ?_⟩
    simp [witnessSets, hv]
  have hindep : ∀ u, G.IsIndepSet (witnessSets u) := by
    intro u
    by_cases hu : u ∈ K
    · -- Clique vertices contribute singleton stable sets.
      rw [hsingle u hu]
      simp
    · -- Outside vertices are paired with a nonneighbor in the clique.
      have hneq : u ≠ partner u hu := by
        intro hEq
        exact hu (hEq ▸ partner_mem u hu)
      have hnotAdj : ¬ G.Adj u (partner u hu) := partner_nonadj u hu
      rw [show witnessSets u = {u, partner u hu} by simp [witnessSets, hu]]
      rw [SimpleGraph.isIndepSet_iff]
      intro a ha b hb hab
      simp at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact False.elim (hab rfl)
      · exact hnotAdj
      · simpa [SimpleGraph.adj_comm] using hnotAdj
      · exact False.elim (hab rfl)
  have htight : ∀ v, K.sum (fun u ↦ stableSetIndicator (witnessSets v) u) = 1 := by
    intro v
    by_cases hv : v ∈ K
    · -- A clique singleton hits the clique sum exactly once.
      rw [hsingle v hv, stableSetIndicator_singleton]
      simp [hv]
    · -- An outside witness contributes only through its chosen clique partner.
      have hneq : v ≠ partner v hv := by
        intro hEq
        exact hv (hEq ▸ partner_mem v hv)
      rw [show witnessSets v = {v, partner v hv} by simp [witnessSets, hv]]
      rw [stableSetIndicator_pair_of_ne hneq]
      simp [Finset.sum_add_distrib, hv, partner_mem v hv]
  refine ⟨witnessSets, hindep, htight, ?_⟩
  -- Linear independence of the witness vectors implies affine independence.
  exact (cliqueWitnessLinearIndependent hsingle hmem hpair).affineIndependent

open scoped Classical in
/-- The coordinate-zero face at `v` contains the origin and the
singleton indicators away from `v`. -/
private lemma coordinateZeroFaceAffineIndependentFamily (v : V) :
    AffineIndependent ℝ
      (fun o : Option {u : V // u ≠ v} ↦
        Option.elim o (0 : V → ℝ) (fun u ↦ Pi.single u.1 1)) := by
  classical
  let U := {u : V // u ≠ v}
  let p : Option U → V → ℝ :=
    fun o ↦ Option.elim o (0 : V → ℝ) (fun u ↦ Pi.single u.1 1)
  let e : {o : Option U // o ≠ none} → U := fun o ↦
    match o with
    | ⟨none, hnone⟩ => False.elim (hnone rfl)
    | ⟨some u, _⟩ => u
  have he_injective : Function.Injective e := by
    intro a b hab
    rcases a with ⟨oa, hoa⟩
    rcases b with ⟨ob, hob⟩
    cases oa with
    | none => exact False.elim (hoa rfl)
    | some ua =>
        cases ob with
        | none => exact False.elim (hob rfl)
        | some ub =>
            simp only [ne_eq] at hab
            subst hab
            rfl
  have hcomp_injective : Function.Injective (fun i : {o : Option U // o ≠ none} ↦ (e i).1) := by
    intro a b hab
    apply he_injective
    exact Subtype.ext hab
  -- Affine independence again reduces to standard basis vectors.
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p none]
  have hvsub :
      (fun i : {o : Option U // o ≠ none} ↦ (p i -ᵥ p none : V → ℝ)) =
        fun i : {o : Option U // o ≠ none} ↦ Pi.single (e i).1 1 := by
    funext i
    rcases i with ⟨o, ho⟩
    cases o with
    | none => exact False.elim (ho rfl)
    | some u =>
        simp [p, e, vsub_eq_sub]
  rw [hvsub]
  exact (Pi.linearIndependent_single_one V ℝ).comp _ hcomp_injective

/-- The coordinate-zero face of `(stableSetPolytope G)` is itself a facet. -/
theorem SimpleGraph.isFacetOf_coordinateZeroFace [Nonempty V] (v : V) :
    IsFacetOf (stableSetPolytope G) (SimpleGraph.coordinateZeroFace G v) := by
  classical
  let F : Set (V → ℝ) := SimpleGraph.coordinateZeroFace G v
  have hzero_mem : (0 : V → ℝ) ∈ F := by
    -- The empty stable set witnesses nonemptiness of the face.
    rw [SimpleGraph.mem_coordinateZeroFace_iff]
    refine ⟨?_, by simp⟩
    have h0 : stableSetIndicator (∅ : Finset V) ∈ (stableSetPolytope G) :=
      stableSetIndicator_mem_stableSetPolytope (G := G) (by simp)
    simpa [stableSetIndicator_empty] using h0
  have hvalid : ∀ ⦃x : V → ℝ⦄, x ∈ (stableSetPolytope G) → (-Pi.single v (1 : ℝ) : V → ℝ) ⬝ᵥ x ≤ 0 := by
    intro x hx
    have hxv : 0 ≤ x v := coordinateNonneg_on_stableSetPolytope (G := G) v hx
    simpa [dotProduct, Pi.single_apply] using (neg_nonpos.mpr hxv)
  have hF_exposed : IsExposed ℝ (stableSetPolytope G) F := by
    -- The coordinate-zero slice is the equality case of the valid nonnegativity inequality.
    have hEq :
        F = {x : V → ℝ | x ∈ (stableSetPolytope G) ∧ (-Pi.single v (1 : ℝ) : V → ℝ) ⬝ᵥ x = 0} := by
      ext x
      simp [F, SimpleGraph.coordinateZeroFace, dotProduct, Pi.single_apply]
    have hzero_stab : (0 : V → ℝ) ∈ (stableSetPolytope G) :=
      (SimpleGraph.mem_coordinateZeroFace_iff G v 0).1 hzero_mem |>.1
    rw [hEq]
    exact equalitySetIsExposed hvalid hzero_stab (by simp)
  have hdir_le :
      (affineSpan ℝ F).direction ≤ LinearMap.ker (LinearMap.proj v) := by
    -- Differences of tight points preserve the vanishing `v`-coordinate.
    have hEq :
        F = {x : V → ℝ | x ∈ (stableSetPolytope G) ∧ (Pi.single v (1 : ℝ)) ⬝ᵥ x = 0} := by
      ext x
      simp [F, SimpleGraph.coordinateZeroFace, dotProduct, Pi.single_apply]
    rw [hEq]
    have hproj : stableSetDotProductLinearMap (Pi.single v 1) = LinearMap.proj v := by
      ext x
      simp [stableSetDotProductLinearMap_apply, dotProduct, Pi.single_apply, eq_comm]
    simpa only [hproj] using
      (equalitySetDirectionLeKer
        (P := (stableSetPolytope G)) (c := Pi.single v (1 : ℝ)) (x₀ := 0) (δ := 0) (by simp) :
          (affineSpan ℝ {x : V → ℝ | x ∈ (stableSetPolytope G) ∧ (Pi.single v (1 : ℝ)) ⬝ᵥ x = 0}).direction ≤
            LinearMap.ker (stableSetDotProductLinearMap (Pi.single v (1 : ℝ))))
  have hface_dim_lower :
      Fintype.card V - 1 ≤ Module.finrank ℝ (affineSpan ℝ F).direction := by
    let U := {u : V // u ≠ v}
    let p : Option U → V → ℝ :=
      fun o ↦ Option.elim o (0 : V → ℝ) (fun u ↦ Pi.single u.1 1)
    have hp_mem : Set.range p ⊆ F := by
      intro x hx
      rcases hx with ⟨o, rfl⟩
      cases o with
      | none =>
          simpa [F, p] using hzero_mem
      | some u =>
          have hu : stableSetIndicator ({u.1} : Finset V) ∈ (stableSetPolytope G) :=
            stableSetIndicator_mem_stableSetPolytope (G := G) (by simp)
          have huFace : (Pi.single u.1 (1 : ℝ) : V → ℝ) ∈ SimpleGraph.coordinateZeroFace G v := by
            rw [SimpleGraph.mem_coordinateZeroFace_iff]
            refine ⟨?_, ?_⟩
            · simpa [stableSetIndicator_singleton] using hu
            · simp [Pi.single_apply, u.2]
          simpa [F, p] using huFace
    have hp_affine : AffineIndependent ℝ p := by
      simpa [p] using coordinateZeroFaceAffineIndependentFamily (V := V) v
    have hp_dim :
        Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction = Fintype.card V - 1 := by
      have hsubtype_card :
          Fintype.card U = Fintype.card V - 1 := by
        simpa [U] using (Fintype.card_subtype_compl (p := fun u : V ↦ u = v))
      have hcard : Fintype.card (Option U) = Fintype.card V := by
        calc
          Fintype.card (Option U) = Fintype.card U + 1 := by simp
          _ = (Fintype.card V - 1) + 1 := by rw [hsubtype_card]
          _ = Fintype.card V := by
            exact Nat.sub_add_cancel (Nat.succ_le_of_lt Fintype.card_pos)
      rw [direction_affineSpan]
      exact hp_affine.finrank_vectorSpan <| by
        simpa [hcard] using (Nat.sub_add_cancel (Nat.succ_le_of_lt Fintype.card_pos)).symm
    have hspan_le : affineSpan ℝ (Set.range p) ≤ affineSpan ℝ F :=
      affineSpan_mono ℝ hp_mem
    simpa [hp_dim] using Submodule.finrank_mono (AffineSubspace.direction_le hspan_le)
  have hproj_ne : (LinearMap.proj v : (V → ℝ) →ₗ[ℝ] ℝ) ≠ 0 := by
    intro hzero
    have hEval := congrArg (fun L : (V → ℝ) →ₗ[ℝ] ℝ ↦ L (Pi.single v 1)) hzero
    simp at hEval
  have hface_dim_upper :
      Module.finrank ℝ (affineSpan ℝ F).direction ≤ Fintype.card V - 1 := by
    simpa [finrankKerEqCardSubOne (V := V) hproj_ne] using Submodule.finrank_mono hdir_le
  have hpoly_dim :
      Module.finrank ℝ (affineSpan ℝ (stableSetPolytope G)).direction = Fintype.card V := by
    rw [affineSpan_stableSetPolytope_eq_top (G := G), AffineSubspace.direction_top,
      finrank_top, Module.finrank_fintype_fun_eq_card]
  rw [isFacetOf_iff]
  refine ⟨⟨0, hzero_mem⟩, hF_exposed, ?_⟩
  have hface_dim :
      Module.finrank ℝ (affineSpan ℝ F).direction = Fintype.card V - 1 :=
    le_antisymm hface_dim_upper hface_dim_lower
  calc
    Module.finrank ℝ (affineSpan ℝ F).direction + 1 = Fintype.card V := by
      rw [hface_dim]
      exact Nat.sub_add_cancel (Nat.succ_le_of_lt Fintype.card_pos)
    _ = Module.finrank ℝ (affineSpan ℝ (stableSetPolytope G)).direction := hpoly_dim.symm

/-- In a full-dimensional ambient polytope, two facets coincide as soon
as one is contained in the other. -/
private lemma facet_eq_of_subset
    {P F H : Set (V → ℝ)}
    (hP_dim : Module.finrank ℝ (affineSpan ℝ P).direction = Fintype.card V)
    (hF : IsFacetOf P F)
    (hH : IsFacetOf P H)
    (hsubset : F ⊆ H) :
    F = H := by
  classical
  rcases hF with ⟨hF_nonempty, hF_exposed, hF_codim⟩
  rcases hH with ⟨hH_nonempty, hH_exposed, hH_codim⟩
  obtain ⟨xF, hxF⟩ := hF_nonempty
  have hxFH : xF ∈ H := hsubset hxF
  have hdim_eq :
      Module.finrank ℝ (affineSpan ℝ F).direction =
        Module.finrank ℝ (affineSpan ℝ H).direction := by
    omega
  have h_aff_le : affineSpan ℝ F ≤ affineSpan ℝ H := affineSpan_mono ℝ hsubset
  have hdir_eq :
      (affineSpan ℝ F).direction = (affineSpan ℝ H).direction := by
    exact Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le h_aff_le) hdim_eq
  have hspan_eq :
      affineSpan ℝ F = affineSpan ℝ H := by
    -- Equal directions and a common point identify the two affine spans.
    refine (AffineSubspace.eq_iff_direction_eq_of_mem
      (subset_affineSpan ℝ _ hxF) (subset_affineSpan ℝ _ hxFH)).2 hdir_eq
  obtain ⟨l, hF_eq⟩ := hF_exposed ⟨xF, hxF⟩
  have hxF_face : xF ∈ l.toExposed P := by
    simpa [hF_eq, ContinuousLinearMap.toExposed] using hxF
  have hxF_mem : xF ∈ P := hxF_face.1
  have hxF_max : ∀ y, y ∈ P → l y ≤ l xF := hxF_face.2
  have hlevel : ∀ ⦃x : V → ℝ⦄, x ∈ F → l x = l xF := by
    intro x hx
    have hx_face : x ∈ l.toExposed P := by
      simpa [hF_eq, ContinuousLinearMap.toExposed] using hx
    exact le_antisymm (hxF_max x hx_face.1) (hx_face.2 xF hxF_mem)
  have hlevel_aff :
      ∀ ⦃x : V → ℝ⦄, x ∈ affineSpan ℝ F → l x = l xF := by
    intro x hx
    refine affineSpan_induction (k := ℝ) (s := F) (p := fun y : V → ℝ ↦ l y = l xF) hx ?_ ?_
    · intro y hy
      exact hlevel hy
    · intro c u v w hu hv hw
      -- The exposing functional stays constant on the whole affine span of `F`.
      change l (c • (u - v) + w) = l xF
      calc
        l (c • (u - v) + w) = c * (l u - l v) + l w := by
            simp [map_add, map_sub]
        _ = l xF := by
            simp [hu, hv, hw]
  ext x
  constructor
  · intro hx
    exact hsubset hx
  · intro hx
    have hx_aff : x ∈ affineSpan ℝ F := by
      simpa [hspan_eq] using subset_affineSpan ℝ H hx
    have hx_level : l x = l xF := hlevel_aff hx_aff
    have hx_exposed : x ∈ l.toExposed P := by
      refine ⟨hH_exposed.subset hx, ?_⟩
      intro y hy
      calc
        l y ≤ l xF := hxF_max y hy
        _ = l x := hx_level.symm
    simpa [hF_eq, ContinuousLinearMap.toExposed] using hx_exposed

end CliqueFacetHelpers

section SupportedFacetHelpers

variable [Fintype V]

/-- Vectors supported on `S` are exactly the coordinate subspace
`Pi.spanSubset ℝ S`. -/
private lemma mem_supportSpanSubset_iff
    (S : Finset V) (x : V → ℝ) :
    x ∈ Pi.spanSubset ℝ (↑S : Set V) ↔ ∀ v, v ∉ S → x v = 0 := by
  classical
  -- `Pi.spanSubset` is the canonical supported-coordinate subspace for the finite support `S`.
  rw [Pi.mem_spanSubset_iff]
  constructor
  · intro hx v hv
    exact hx v (by simpa using hv)
  · intro hx v hv
    exact hx v (by simpa using hv)

/-- The support restriction `zero_outside S` lies in the canonical
supported-coordinate subspace. -/
private lemma zeroOutside_subset_supportSpanSubset
    (S : Finset V) :
    zero_outside S ⊆ (Pi.spanSubset ℝ (↑S : Set V) : Set (V → ℝ)) := by
  classical
  intro x hx
  -- The zero-outside predicate is exactly the support condition for `Pi.spanSubset`.
  exact (mem_supportSpanSubset_iff (S := S) x).2 <|
    (mem_zero_outside_iff S x).1 hx

/-- The affine-span direction of any support-restricted set stays inside
the corresponding supported-coordinate subspace. -/
private lemma direction_le_supportSpanSubset_of_subset_zeroOutside
    (S : Finset V) {P : Set (V → ℝ)}
    (hP : P ⊆ zero_outside S) :
    (affineSpan ℝ P).direction ≤ Pi.spanSubset ℝ (↑S : Set V) := by
  classical
  let H : AffineSubspace ℝ (V → ℝ) :=
    AffineSubspace.mk' (0 : V → ℝ) (Pi.spanSubset ℝ (↑S : Set V))
  have hP_le_H : P ⊆ H := by
    intro x hx
    change x -ᵥ (0 : V → ℝ) ∈ Pi.spanSubset ℝ (↑S : Set V)
    rw [mem_supportSpanSubset_iff]
    -- Subtracting the base point `0` does not change the support restriction.
    simpa [vsub_eq_sub] using (mem_zero_outside_iff S x).1 (hP hx)
  have h_aff_le : affineSpan ℝ P ≤ H := (affineSpan_le).2 hP_le_H
  -- Passing to directions drops the affine base point and keeps the support subspace.
  simpa [H] using
    (AffineSubspace.direction_le h_aff_le :
      (affineSpan ℝ P).direction ≤ H.direction)

/-- The support-restricted stable-set polytope spans the full supported
coordinate subspace on `S`. -/
theorem SimpleGraph.finrank_supportedStableSetPolytope
    (S : Finset V) :
    Module.finrank ℝ (affineSpan ℝ ((stableSetPolytope G) ∩ zero_outside S)).direction = S.card := by
  classical
  let P : Set (V → ℝ) := (stableSetPolytope G) ∩ zero_outside S
  have hzero_mem : (0 : V → ℝ) ∈ P := by
    -- The empty stable set contributes the origin, which is supported on every finite set.
    refine ⟨?_, ?_⟩
    · have h0 : stableSetIndicator (∅ : Finset V) ∈ (stableSetPolytope G) :=
        stableSetIndicator_mem_stableSetPolytope (G := G) (by simp)
      simpa [stableSetIndicator_empty] using h0
    · rw [mem_zero_outside_iff]
      intro v hv
      simp
  have h_direction :
      (affineSpan ℝ P).direction = Submodule.span ℝ P := by
    -- Because the origin lies in `P`, its affine directions are exactly the linear span of `P`.
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hzero_mem]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [P, vsub_eq_sub]
    · intro hx
      refine ⟨x, hx, ?_⟩
      simp [vsub_eq_sub]
  have h_span_le :
      Submodule.span ℝ P ≤ Pi.spanSubset ℝ (↑S : Set V) := by
    -- Every point of the support restriction already lies in the supported-coordinate subspace.
    refine Submodule.span_le.mpr ?_
    intro x hx
    exact zeroOutside_subset_supportSpanSubset (S := S) hx.2
  have h_span_ge :
      Pi.spanSubset ℝ (↑S : Set V) ≤ Submodule.span ℝ P := by
    -- Each supported coordinate basis vector appears as a singleton stable-set indicator.
    rw [Pi.spanSubset]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, hvS, rfl⟩
    have hv_mem : Pi.single v (1 : ℝ) ∈ P := by
      refine ⟨?_, ?_⟩
      · have hsingle : stableSetIndicator ({v} : Finset V) ∈ (stableSetPolytope G) :=
          stableSetIndicator_mem_stableSetPolytope (G := G) (by simp)
        simpa [stableSetIndicator_singleton] using hsingle
      · rw [mem_zero_outside_iff]
        intro u hu
        have huv : u ≠ v := by
          intro huv
          exact hu (huv ▸ hvS)
        simp [Pi.single_apply, huv]
    exact Submodule.subset_span hv_mem
  have h_span :
      Submodule.span ℝ P = Pi.spanSubset ℝ (↑S : Set V) :=
    le_antisymm h_span_le h_span_ge
  -- The support restriction has the same dimension as the supported-coordinate subspace.
  calc
    Module.finrank ℝ (affineSpan ℝ P).direction
        = Module.finrank ℝ (Submodule.span ℝ P) := by
            rw [h_direction]
    _ = Module.finrank ℝ (Pi.spanSubset ℝ (↑S : Set V)) := by
          rw [h_span]
    _ = Set.ncard (↑S : Set V) := by
          rw [Pi.dim_spanSubset]
    _ = S.card := by
          simpa using (Set.ncard_coe_finset S)

/-- If a linear functional takes value `1` on a vector of `D`, then
`D ∩ ker L` has codimension one inside `D`. -/
private theorem supportSubspace_finrank_inf_ker_add_one_of_eval_one
    (D : Submodule ℝ (V → ℝ)) (L : (V → ℝ) →ₗ[ℝ] ℝ) {w : V → ℝ}
    (hwD : w ∈ D) (hw : L w = 1) :
    Module.finrank ℝ ↥(D ⊓ LinearMap.ker L) + 1 = Module.finrank ℝ ↥D := by
  classical
  have hne : L.domRestrict D ≠ 0 := by
    -- Evaluating the restricted functional at the chosen witness prevents it from vanishing.
    intro hzero
    have hvalue := congrArg (fun f : D →ₗ[ℝ] ℝ ↦ f ⟨w, hwD⟩) hzero
    simpa [LinearMap.domRestrict_apply, hw] using hvalue
  have hdim :
      Module.finrank ℝ ↥(LinearMap.ker (L.domRestrict D)) + 1 =
        Module.finrank ℝ ↥D := by
    simpa using Module.Dual.finrank_ker_add_one_of_ne_zero (f := L.domRestrict D) hne
  have hmap :
      (LinearMap.ker (L.domRestrict D)).map D.subtype = D ⊓ LinearMap.ker L := by
    rw [LinearMap.ker_domRestrict, Submodule.map_comap_subtype]
  have hfin :
      Module.finrank ℝ ↥(D ⊓ LinearMap.ker L) =
        Module.finrank ℝ ↥(LinearMap.ker (L.domRestrict D)) := by
    -- The subtype embedding identifies the restricted kernel with the ambient kernel cut.
    rw [← hmap]
    simpa using
      (Submodule.finrank_map_subtype_eq (R := ℝ) (p := D)
        (q := LinearMap.ker (L.domRestrict D)))
  calc
    Module.finrank ℝ ↥(D ⊓ LinearMap.ker L) + 1
        = Module.finrank ℝ ↥(LinearMap.ker (L.domRestrict D)) + 1 := by
            rw [hfin]
    _ = Module.finrank ℝ ↥D := hdim

/-- The supported zero-sum subspace on a nonempty finite support has
dimension `|S| - 1`. -/
private theorem supportRestrictedZeroSum_finrank
    (S : Finset V) (hS : S.Nonempty) :
    Module.finrank ℝ
        ↥(Pi.spanSubset ℝ (↑S : Set V) ⊓
          LinearMap.ker (stableSetDotProductLinearMap (stableSetIndicator S))) =
      S.card - 1 := by
  classical
  rcases hS with ⟨v, hvS⟩
  let D : Submodule ℝ (V → ℝ) := Pi.spanSubset ℝ (↑S : Set V)
  let L : (V → ℝ) →ₗ[ℝ] ℝ := stableSetDotProductLinearMap (stableSetIndicator S)
  have hvD : (Pi.single v (1 : ℝ) : V → ℝ) ∈ D := by
    -- The support basis vector at `v` is one of the generators of `Pi.spanSubset`.
    rw [Pi.mem_spanSubset_iff]
    intro u hu
    have huv : u ≠ v := by
      intro huv
      exact hu (huv ▸ hvS)
    simp [Pi.single_apply, huv]
  have hv_eval : L (Pi.single v (1 : ℝ)) = 1 := by
    -- The indicator of `S` evaluates to `1` on the basis vector anchored at a support vertex.
    calc
      L (Pi.single v (1 : ℝ))
          = stableSetIndicator S ⬝ᵥ (Pi.single v (1 : ℝ)) := by
              simp [L, stableSetDotProductLinearMap_apply]
      _ = S.sum (Pi.single v (1 : ℝ)) := by
            rw [stableSetIndicator_dotProduct]
      _ = 1 := by
            simp [hvS]
  have hcodim :
      Module.finrank ℝ ↥(D ⊓ LinearMap.ker L) + 1 = Module.finrank ℝ ↥D := by
    -- Restrict the sum functional to the supported-coordinate subspace and apply the codimension
    -- one kernel theorem inside the supported-coordinate ambient subspace.
    exact supportSubspace_finrank_inf_ker_add_one_of_eval_one D L hvD hv_eval
  have hdim_D : Module.finrank ℝ ↥D = S.card := by
    -- The supported-coordinate subspace has one degree of freedom per support vertex.
    calc
      Module.finrank ℝ ↥D = Module.finrank ℝ (Pi.spanSubset ℝ (↑S : Set V)) := by
        rfl
      _ = Set.ncard (↑S : Set V) := by
            rw [Pi.dim_spanSubset]
      _ = S.card := by
            simpa using (Set.ncard_coe_finset S)
  -- Rearranging the codimension-one equality gives the desired support-size-minus-one formula.
  have hcard_pos : 1 ≤ S.card := by
    exact Finset.card_pos.mpr ⟨v, hvS⟩
  have hdim_inter :
      Module.finrank ℝ ↥(D ⊓ LinearMap.ker L) = S.card - 1 := by
    omega
  simpa [D, L] using hdim_inter

/-- An equality slice inside the support restriction has direction
contained in the supported zero-sum subspace. -/
private lemma equalitySliceDirection_le_supportZeroSum
    (S : Finset V) (P : Set (V → ℝ)) (δ : ℝ) (x₀ : V → ℝ)
    (hx₀_eq : S.sum x₀ = δ) :
    (affineSpan ℝ {x : V → ℝ | x ∈ P ∩ zero_outside S ∧ S.sum x = δ}).direction ≤
      Pi.spanSubset ℝ (↑S : Set V) ⊓
        LinearMap.ker (stableSetDotProductLinearMap (stableSetIndicator S)) := by
  classical
  have hsupport :
      (affineSpan ℝ {x : V → ℝ | x ∈ P ∩ zero_outside S ∧ S.sum x = δ}).direction ≤
        Pi.spanSubset ℝ (↑S : Set V) := by
    -- The face points already satisfy the support restriction, so every difference stays
    -- supported on `S`.
    apply direction_le_supportSpanSubset_of_subset_zeroOutside (S := S)
    intro x hx
    exact hx.1.2
  have hsum :
      (affineSpan ℝ {x : V → ℝ | x ∈ P ∩ zero_outside S ∧ S.sum x = δ}).direction ≤
        LinearMap.ker (stableSetDotProductLinearMap (stableSetIndicator S)) := by
    have hx₀_dot : stableSetIndicator S ⬝ᵥ x₀ = δ := by
      simpa [stableSetIndicator_dotProduct] using hx₀_eq
    have hEq :
        {x : V → ℝ | x ∈ P ∩ zero_outside S ∧ S.sum x = δ} =
          {x : V → ℝ |
            x ∈ P ∩ zero_outside S ∧
              stableSetIndicator S ⬝ᵥ x = δ} := by
      ext x
      simp [stableSetIndicator_dotProduct]
    rw [hEq]
    exact equalitySetDirectionLeKer
      (P := P ∩ zero_outside S) (c := stableSetIndicator S) (x₀ := x₀) (δ := δ) hx₀_dot
  -- Combine the support restriction and the equality-preserving kernel inclusion.
  exact le_inf hsupport hsum

open scoped Classical in
/-- Cyclic coordinate differences generate every supported vector
whose coordinate sum is zero. -/
private lemma supportedZeroSum_le_of_cyclicSteps
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι ↪ V) (σ : Equiv.Perm ι) (i₀ : ι) (D : Submodule ℝ (V → ℝ))
    (hcycle : σ.IsCycle) (hsupport : σ.support = Finset.univ)
    (hsteps : ∀ i,
      (Pi.single (f i) (1 : ℝ) - Pi.single (f (σ i)) 1 : V → ℝ) ∈ D) :
    Pi.spanSubset ℝ (↑(Finset.univ.map f) : Set V) ⊓
        LinearMap.ker
          (stableSetDotProductLinearMap (stableSetIndicator (Finset.univ.map f))) ≤ D := by
  classical
  have hmove : ∀ i, σ i ≠ i := by
    intro i
    exact Equiv.Perm.mem_support.mp <| by simpa [hsupport]
  have horbit : ∀ n i,
      (Pi.single (f i) (1 : ℝ) - Pi.single (f ((σ ^ n) i)) 1 : V → ℝ) ∈ D := by
    intro n
    induction n with
    | zero =>
        intro i
        simp
    | succ n hn =>
        intro i
        have hfirst := hn i
        have hlast := hsteps ((σ ^ n) i)
        -- The two adjacent orbit differences telescope to the longer orbit difference.
        simpa [pow_succ', sub_eq_add_neg, add_assoc] using D.add_mem hfirst hlast
  have hdiff : ∀ i,
      (Pi.single (f i) (1 : ℝ) - Pi.single (f i₀) 1 : V → ℝ) ∈ D := by
    intro i
    obtain ⟨n, hn⟩ := hcycle.exists_pow_eq (hmove i) (hmove i₀)
    simpa [hn] using horbit n i
  intro x hx
  have hxSupport : x ∈ Pi.spanSubset ℝ (↑(Finset.univ.map f) : Set V) := hx.1
  have hxSum : ∑ i : ι, x (f i) = 0 := by
    have hker := LinearMap.mem_ker.mp hx.2
    rw [stableSetDotProductLinearMap_apply, stableSetIndicator_dotProduct] at hker
    simpa using hker
  have hxExpand :
      x = ∑ i : ι, x (f i) •
        (Pi.single (f i) (1 : ℝ) - Pi.single (f i₀) 1 : V → ℝ) := by
    funext v
    by_cases hv : v ∈ Finset.univ.map f
    · rw [Finset.mem_map] at hv
      obtain ⟨i, -, rfl⟩ := hv
      by_cases hi₀ : i = i₀
      · subst i
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply,
          f.injective.eq_iff, smul_eq_mul]
        calc
          x (f i₀) = x (f i₀) - ∑ j, x (f j) := by rw [hxSum, sub_zero]
          _ = ∑ j, x (f j) * ((if i₀ = j then 1 else 0) - 1) := by
            simp [mul_sub, Finset.sum_sub_distrib]
      · simp [Pi.single_apply, f.injective.eq_iff, hi₀]
    · have hxv : x v = 0 :=
        (mem_supportSpanSubset_iff (S := Finset.univ.map f) x).1 hxSupport v hv
      have hne : ∀ i, f i ≠ v := by
        intro i hi
        apply hv
        exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩
      simp [hxv, Pi.single_apply, hne]
  rw [hxExpand]
  exact Submodule.sum_mem D fun i _ ↦ D.smul_mem (x (f i)) (hdiff i)

/-- A nonempty valid supported equality slice is a facet once its
directions contain the full supported zero-sum subspace. -/
private theorem supportedStableSetEquality_isFacetOf
    (S : Finset V) (δ : ℝ) (hS : S.Nonempty)
    (hvalid : ∀ ⦃x : V → ℝ⦄, x ∈ (stableSetPolytope G) → S.sum x ≤ δ)
    (hfaceNonempty :
      {x : V → ℝ | x ∈ (stableSetPolytope G) ∩ zero_outside S ∧ S.sum x = δ}.Nonempty)
    (hlower :
      Pi.spanSubset ℝ (↑S : Set V) ⊓
          LinearMap.ker (stableSetDotProductLinearMap (stableSetIndicator S)) ≤
        (affineSpan ℝ
          {x : V → ℝ | x ∈ (stableSetPolytope G) ∩ zero_outside S ∧ S.sum x = δ}).direction) :
    IsFacetOf ((stableSetPolytope G) ∩ zero_outside S)
      {x : V → ℝ | x ∈ (stableSetPolytope G) ∩ zero_outside S ∧ S.sum x = δ} := by
  classical
  let F : Set (V → ℝ) :=
    {x : V → ℝ | x ∈ (stableSetPolytope G) ∩ zero_outside S ∧ S.sum x = δ}
  obtain ⟨x₀, hx₀⟩ := hfaceNonempty
  have hx₀Dot : stableSetIndicator S ⬝ᵥ x₀ = δ := by
    simpa [stableSetIndicator_dotProduct] using hx₀.2
  have hvalidSupported :
      ∀ ⦃x : V → ℝ⦄, x ∈ (stableSetPolytope G) ∩ zero_outside S →
        stableSetIndicator S ⬝ᵥ x ≤ δ := by
    intro x hx
    simpa [stableSetIndicator_dotProduct] using hvalid hx.1
  have hExposed : IsExposed ℝ ((stableSetPolytope G) ∩ zero_outside S) F := by
    -- Validity and the chosen tight point expose precisely the equality slice.
    simpa [F, stableSetIndicator_dotProduct] using
      equalitySetIsExposed hvalidSupported hx₀.1 hx₀Dot
  have hupper :
      (affineSpan ℝ F).direction ≤
        Pi.spanSubset ℝ (↑S : Set V) ⊓
          LinearMap.ker (stableSetDotProductLinearMap (stableSetIndicator S)) := by
    simpa [F] using
      equalitySliceDirection_le_supportZeroSum S ((stableSetPolytope G)) δ x₀ hx₀.2
  have hDirection :
      (affineSpan ℝ F).direction =
        Pi.spanSubset ℝ (↑S : Set V) ⊓
          LinearMap.ker (stableSetDotProductLinearMap (stableSetIndicator S)) := by
    exact le_antisymm hupper (by simpa [F] using hlower)
  rw [isFacetOf_iff]
  refine ⟨⟨x₀, hx₀⟩, hExposed, ?_⟩
  -- The direction equality reduces the facet equation to the two established support dimensions.
  calc
    Module.finrank ℝ (affineSpan ℝ F).direction + 1 = (S.card - 1) + 1 := by
      rw [hDirection, supportRestrictedZeroSum_finrank S hS]
    _ = S.card := Nat.sub_add_cancel (Finset.one_le_card.mpr hS)
    _ = Module.finrank ℝ (affineSpan ℝ ((stableSetPolytope G) ∩ zero_outside S)).direction := by
      rw [SimpleGraph.finrank_supportedStableSetPolytope]

end SupportedFacetHelpers

section FacetCombinatorialHelpers

variable [Fintype V]

/-- A zero cyclic offset identifies its two endpoints. -/
private lemma cyclicOffset_eq_zero_iff {m : ℕ} [NeZero m] (i j : Fin m) :
    Fin.cyclicOffset i j = 0 ↔ i = j := by
  classical
  -- Modular subtraction is zero exactly when the two residues agree.
  rw [Fin.cyclicOffset_eq_sub_val]
  constructor
  · intro h
    have hsub : j - i = 0 := Fin.ext h
    exact (sub_eq_zero.mp hsub).symm
  · rintro rfl
    simp

/-- Cyclic offset one is the successor relation generated by
`finRotate`. -/
private lemma cyclicOffset_eq_one_iff {m : ℕ} [NeZero m] (hm : 2 ≤ m) (i j : Fin m) :
    Fin.cyclicOffset i j = 1 ↔ j = finRotate m i := by
  classical
  -- Translate the numerical offset to an equality in the additive group `Fin m`.
  rw [Fin.cyclicOffset_eq_sub_val]
  constructor
  · intro h
    have hone : (j - i : Fin m) = 1 := by
      apply Fin.ext
      simpa [Fin.val_one', Nat.mod_eq_of_lt hm] using h
    have hadd := congrArg (fun z : Fin m ↦ z + i) hone
    simpa [finRotate_apply, add_comm] using hadd
  · rintro rfl
    rw [finRotate_apply, add_comm, add_sub_cancel_right]
    simp [Fin.val_one', Nat.mod_eq_of_lt hm]

/-- The two directed offsets between distinct cyclic indices sum to
the full cycle length. -/
private lemma cyclicOffset_add_reverse {m : ℕ} [NeZero m]
    (i j : Fin m) (hij : i ≠ j) :
    Fin.cyclicOffset i j + Fin.cyclicOffset j i = m := by
  classical
  -- The two nonzero residues add to a positive multiple of `m` smaller than `2 * m`.
  rw [Fin.cyclicOffset_eq_sub_val, Fin.cyclicOffset_eq_sub_val]
  have hsumFin : (j - i) + (i - j) = 0 := by abel
  have hmod : ((j - i).1 + (i - j).1) % m = 0 := by
    have hval := congrArg Fin.val hsumFin
    change ((j - i).1 + (i - j).1) % m = 0 at hval
    exact hval
  have hleftPos : 0 < (j - i).1 := by
    have hne : j - i ≠ 0 := sub_ne_zero.mpr hij.symm
    exact Nat.pos_of_ne_zero (fun hzero ↦ hne (Fin.ext hzero))
  have hrightPos : 0 < (i - j).1 := by
    have hne : i - j ≠ 0 := sub_ne_zero.mpr hij
    exact Nat.pos_of_ne_zero (fun hzero ↦ hne (Fin.ext hzero))
  have hdvd : m ∣ (j - i).1 + (i - j).1 := Nat.dvd_of_mod_eq_zero hmod
  rcases hdvd with ⟨t, ht⟩
  have hleftLt := (j - i).2
  have hrightLt := (i - j).2
  have hmPos : 0 < m := NeZero.pos m
  have htPos : 0 < t := by
    by_contra htZero
    have htEq : t = 0 := Nat.eq_zero_of_not_pos htZero
    rw [htEq, mul_zero] at ht
    omega
  have htLt : t < 2 := by
    apply (Nat.mul_lt_mul_left hmPos).mp
    rw [← ht]
    omega
  have htEq : t = 1 := by omega
  rw [htEq, mul_one] at ht
  exact ht

/-- Two successive cyclic rotations are at cyclic distance at least
two in both directions when the cycle has at least five vertices. -/
private lemma cyclicOffset_secondSuccessor_ge_two
    {m : ℕ} [NeZero m] (hm : 5 ≤ m) (i : Fin m) :
    2 ≤ Fin.cyclicOffset ((finRotate m) ((finRotate m) i)) i ∧
      2 ≤ Fin.cyclicOffset i ((finRotate m) ((finRotate m) i)) := by
  classical
  let σ : Equiv.Perm (Fin m) := finRotate m
  have hcycle : σ.IsCycle := by
    simpa [σ] using isCycle_finRotate_of_le (le_trans (by decide : 2 ≤ 5) hm)
  have hsupport : σ.support = Finset.univ := by
    simpa [σ] using support_finRotate_of_le (le_trans (by decide : 2 ≤ 5) hm)
  have hmove : σ i ≠ i := by
    exact Equiv.Perm.mem_support.mp <| by simp [hsupport]
  have horder : orderOf σ = m := by
    rw [hcycle.orderOf, hsupport, Finset.card_univ, Fintype.card_fin]
  have hpowNe : ∀ k, 0 < k → k < m → (σ ^ k) i ≠ i := by
    intro k hkPos hkLt hkEq
    have hpow : σ ^ k = 1 := (hcycle.pow_eq_one_iff' hmove).2 hkEq
    have hdvd : orderOf σ ∣ k := orderOf_dvd_iff_pow_eq_one.mpr hpow
    rw [horder] at hdvd
    exact (Nat.not_dvd_of_pos_of_lt hkPos hkLt) hdvd
  have hsecondNe : σ (σ i) ≠ i := by
    simpa [pow_two, Equiv.Perm.mul_apply] using hpowNe 2 (by decide) (by omega)
  have hthirdNe : σ (σ (σ i)) ≠ i := by
    simpa [pow_succ', Equiv.Perm.mul_apply] using hpowNe 3 (by decide) (by omega)
  have hforwardZero : Fin.cyclicOffset i (σ (σ i)) ≠ 0 := by
    intro hzero
    exact hsecondNe ((cyclicOffset_eq_zero_iff i (σ (σ i))).1 hzero |>.symm)
  have hforwardOne : Fin.cyclicOffset i (σ (σ i)) ≠ 1 := by
    intro hone
    have hEq := (cyclicOffset_eq_one_iff (le_trans (by decide : 2 ≤ 5) hm)
      i (σ (σ i))).1 hone
    exact hmove (σ.injective hEq)
  have hbackwardZero : Fin.cyclicOffset (σ (σ i)) i ≠ 0 := by
    intro hzero
    exact hsecondNe ((cyclicOffset_eq_zero_iff (σ (σ i)) i).1 hzero)
  have hbackwardOne : Fin.cyclicOffset (σ (σ i)) i ≠ 1 := by
    intro hone
    have hEq := (cyclicOffset_eq_one_iff (le_trans (by decide : 2 ≤ 5) hm)
      (σ (σ i)) i).1 hone
    exact hthirdNe hEq.symm
  -- Excluding offsets zero and one leaves the required lower bounds.
  dsimp [σ] at hforwardZero hforwardOne hbackwardZero hbackwardOne ⊢
  omega

open scoped Classical in
/-- Summing an indicator over an injectively labelled support counts
the selected labels. -/
private lemma cyclicSupport_sum_indicator_eq_card
    (C : CyclicSupport V) (s : Finset V) :
    C.vertexFinset.sum (stableSetIndicator s) =
      ((Finset.univ.filter fun i : Fin C.length ↦ C.verts i ∈ s).card : ℝ) := by
  classical
  -- Reindex the support sum along its injective cyclic labelling.
  rw [CyclicSupport.vertexFinset, Finset.sum_map]
  simp [stableSetIndicator]

/-- An indicator summed over any containing support has value equal to
the cardinality of its own finite support. -/
private lemma support_sum_indicator_eq_card
    {S s : Finset V} (hsub : s ⊆ S) :
    S.sum (stableSetIndicator s) = (s.card : ℝ) := by
  classical
  -- Only the coordinates of `s` contribute to the larger support sum.
  simp [stableSetIndicator, Finset.sum_ite_mem]
  rw [Finset.inter_eq_right.mpr hsub]

/-- Powers of `finRotate` advance the underlying residue by their
natural-number exponent. -/
private lemma finRotate_pow_apply_val {m : ℕ} [NeZero m]
    (i : Fin m) (k : ℕ) :
    (((finRotate m) ^ k) i).1 = (i.1 + k) % m := by
  classical
  induction k with
  | zero => simpa [Nat.mod_eq_of_lt i.2]
  | succ k hk =>
      -- One more permutation power is one more addition in the cyclic index group.
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.add_def, hk]
      calc
        (((i.1 + k) % m + 1 % m) % m) = ((i.1 + k) + 1) % m :=
          (Nat.add_mod (i.1 + k) 1 m).symm
        _ = (i.1 + (k + 1)) % m := by rw [Nat.add_assoc]

/-- The forward cyclic offset is the exponent carrying its first
endpoint to its second endpoint. -/
private lemma finRotate_pow_cyclicOffset {m : ℕ} [NeZero m]
    (i j : Fin m) :
    ((finRotate m) ^ Fin.cyclicOffset i j) i = j := by
  classical
  -- Modular subtraction followed by addition recovers the endpoint residue.
  apply Fin.ext
  rw [finRotate_pow_apply_val, Fin.cyclicOffset_eq_sub_val]
  change (i + (j - i)).1 = j.1
  have hrecover : i + (j - i) = j := by abel
  exact congrArg Fin.val hrecover

/-- Two powers below the length of a full cyclic rotation agree at one
index only when their exponents agree. -/
private lemma finRotate_pow_apply_injective_below_length
    (C : CycleSupport V) (i : Fin C.length) {a b : ℕ}
    (ha : a < C.length) (hb : b < C.length)
    (happly : ((finRotate C.length) ^ a) i = ((finRotate C.length) ^ b) i) :
    a = b := by
  classical
  let σ : Equiv.Perm (Fin C.length) := finRotate C.length
  have htwoThree : 2 ≤ 3 := by decide
  have htwo : 2 ≤ C.length := le_trans htwoThree C.length_ge_three
  have hcycle : σ.IsCycle := by
    simpa [σ] using isCycle_finRotate_of_le htwo
  have hsupport : σ.support = Finset.univ := by
    simpa [σ] using support_finRotate_of_le htwo
  have hmove : σ i ≠ i := by
    have hiSupport : i ∈ σ.support := by simp [hsupport]
    exact Equiv.Perm.mem_support.mp hiSupport
  have horder : orderOf σ = C.length := by
    rw [hcycle.orderOf, hsupport, Finset.card_univ, Fintype.card_fin]
  have hpows : σ ^ a = σ ^ b := by
    have happly' : (σ ^ a) i = (σ ^ b) i := by simpa [σ] using happly
    exact hcycle.pow_eq_pow_iff.mpr ⟨i, hmove, happly'⟩
  have hmod : a ≡ b [MOD C.length] := by
    rw [← horder]
    exact pow_eq_pow_iff_modEq.mp hpows
  exact hmod.eq_of_lt_of_lt ha hb

/-- A bounded interval of powers in the full cyclic orbit is
injectively labelled by its exponent. -/
private lemma cycleIntervalVerts_injective
    (C : CycleSupport V) (i : Fin C.length) (a m : ℕ)
    (hbound : a + m ≤ C.length) :
    Function.Injective
      (fun k : Fin m ↦ C.verts (((finRotate C.length) ^ (a + k.1)) i)) := by
  classical
  -- Equality of labelled vertices reduces to equality of two exponents below the cycle length.
  intro k l hkl
  have hklt : a + k.1 < C.length := by omega
  have hllt : a + l.1 < C.length := by omega
  have hpowers := finRotate_pow_apply_injective_below_length C i
    (a := a + k.1) (b := a + l.1) hklt hllt
    (C.verts.injective hkl)
  apply Fin.ext
  omega

/-- The labelled vertices in a bounded cyclic interval, packaged as
an embedding. -/
private def cycleIntervalVerts
    (C : CycleSupport V) (i : Fin C.length) (a m : ℕ)
    (hbound : a + m ≤ C.length) : Fin m ↪ V :=
  ⟨fun k ↦ C.verts (((finRotate C.length) ^ (a + k.1)) i),
    cycleIntervalVerts_injective C i a m hbound⟩

/-- The vertices in a cyclic interval form a finite cyclic support.
-/
private def cycleIntervalSupport
    (C : CycleSupport V) (i : Fin C.length) (a m : ℕ)
    (hbound : a + m ≤ C.length) : CyclicSupport V where
  length := m
  verts := cycleIntervalVerts C i a m hbound

/-- The zero-based chord interval satisfies the bound required by its
cyclic-interval embedding. -/
private lemma chordArcInterval_bound
    (C : CycleSupport V) (d : ℕ) (hbound : d + 1 ≤ C.length) :
    0 + (d + 1) ≤ C.length := by
  classical
  -- Removing the harmless zero offset leaves the supplied arc bound.
  omega

/-- A chord interval of forward length at least two has at least three
vertices. -/
private lemma chordArcLength_ge_three (d : ℕ) (hd : 2 ≤ d) :
    3 ≤ d + 1 := by
  classical
  -- Adding the initial vertex turns at least two edges into at least three vertices.
  omega

/-- An interval beginning at a chord endpoint and ending at the other
endpoint is a cycle support once the chord closes it. -/
private def chordArcCycleSupport
    (C : CycleSupport V) (i : Fin C.length) (d : ℕ)
    (hbound : d + 1 ≤ C.length) (hd : 2 ≤ d) : CycleSupport V where
  length := d + 1
  verts := cycleIntervalVerts C i 0 (d + 1) (chordArcInterval_bound C d hbound)
  length_ge_three := chordArcLength_ge_three d hd

/-- The cyclic interval closed by a chord uses only edges of the
ambient graph. -/
private lemma chordArcCycleSupport_isContained
    (C : CycleSupport V) (hC : C.IsContainedIn G) (i : Fin C.length) (d : ℕ)
    (hbound : d + 1 ≤ C.length) (hd : 2 ≤ d)
    (hchord : G.Adj (C.verts i) (C.verts (((finRotate C.length) ^ d) i))) :
    (chordArcCycleSupport C i d hbound hd).IsContainedIn G := by
  classical
  rw [CycleSupport.isContainedIn_iff]
  intro k
  change G.Adj (C.verts (((finRotate C.length) ^ (0 + k.val)) i))
    (C.verts (((finRotate C.length) ^ (0 + ((k.val + 1) % (d + 1)))) i))
  simp only [zero_add]
  by_cases hk : k.1 < d
  · have hadj := hC (((finRotate C.length) ^ k.1) i)
    have hadjRotate : G.Adj
        (C.verts (((finRotate C.length) ^ k.1) i))
        (C.verts (finRotate C.length (((finRotate C.length) ^ k.1) i))) := by
      simpa [finRotate_apply, Fin.add_def] using hadj
    have hnext :
        finRotate C.length (((finRotate C.length) ^ k.1) i) =
          ((finRotate C.length) ^ (k.1 + 1)) i := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hnext] at hadjRotate
    have hsuccLt : k.1 + 1 < d + 1 := by omega
    simpa only [Nat.mod_eq_of_lt hsuccLt] using hadjRotate
  · have hkBound : k.val < d + 1 := k.isLt
    have hkLast : k.val = d := by omega
    simpa [hkLast] using hchord.symm

/-- A cyclic interval has as many distinct vertices as exponents. -/
private lemma cycleIntervalSupport_vertexFinset_card
    (C : CycleSupport V) (i : Fin C.length) (a m : ℕ)
    (hbound : a + m ≤ C.length) :
    (cycleIntervalSupport C i a m hbound).vertexFinset.card = m := by
  classical
  -- The interval labelling is an embedding, so mapping `univ` preserves its cardinality.
  change (Finset.univ.map (cycleIntervalVerts C i a m hbound)).card = m
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Every bounded cyclic interval lies in the original cycle support.
-/
private lemma cycleIntervalSupport_vertexFinset_subset
    (C : CycleSupport V) (i : Fin C.length) (a m : ℕ)
    (hbound : a + m ≤ C.length) :
    (cycleIntervalSupport C i a m hbound).vertexFinset ⊆ C.vertexFinset := by
  classical
  -- Every interval label is visibly one of the original cycle labels.
  intro v hv
  rw [CyclicSupport.mem_vertexFinset_iff] at hv
  rcases hv with ⟨k, rfl⟩
  exact C.mem_vertexFinset_iff.mpr
    ⟨((finRotate C.length) ^ (a + k.1)) i, rfl⟩

/-- Two consecutive disjoint exponent intervals have disjoint vertex
sets in the full cyclic orbit. -/
private lemma cycleIntervalSupport_disjoint
    (C : CycleSupport V) (i : Fin C.length) (m₁ m₂ : ℕ)
    (hfirst : 0 + m₁ ≤ C.length) (hbound : m₁ + m₂ ≤ C.length) :
    Disjoint
      (cycleIntervalSupport C i 0 m₁ hfirst).vertexFinset
      (cycleIntervalSupport C i m₁ m₂ hbound).vertexFinset := by
  classical
  -- An intersection would equate exponents from the disjoint numerical ranges.
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [CyclicSupport.mem_vertexFinset_iff] at hv₁ hv₂
  change ∃ k : Fin m₁,
    (cycleIntervalVerts C i 0 m₁ hfirst) k = v at hv₁
  change ∃ l : Fin m₂,
    (cycleIntervalVerts C i m₁ m₂ hbound) l = v at hv₂
  rcases hv₁ with ⟨k, rfl⟩
  rcases hv₂ with ⟨l, hl⟩
  dsimp only [cycleIntervalSupport, cycleIntervalVerts] at hl
  have hklt : k.1 < C.length := by omega
  have hllt : m₁ + l.1 < C.length := by omega
  have hvertsEq :
      C.verts (((finRotate C.length) ^ k.1) i) =
        C.verts (((finRotate C.length) ^ (m₁ + l.1)) i) := by
    simpa only [cycleIntervalVerts, Function.Embedding.coeFn_mk, zero_add] using hl.symm
  have horbitEq :
      ((finRotate C.length) ^ k.1) i =
        ((finRotate C.length) ^ (m₁ + l.1)) i := by
    exact C.verts.injective hvertsEq
  have hpowers := finRotate_pow_apply_injective_below_length C i
    (a := k.1) (b := m₁ + l.1) hklt hllt
    horbitEq
  omega

open scoped Classical in
/-- Two consecutive exponent intervals whose lengths sum to the cycle
length partition the original vertex support. -/
private lemma cycleIntervalSupport_union_eq_vertexFinset
    (C : CycleSupport V) (i : Fin C.length) (m₁ m₂ : ℕ)
    (hfirst : 0 + m₁ ≤ C.length) (hsecond : m₁ + m₂ ≤ C.length)
    (hlength : C.length = m₁ + m₂) :
    (cycleIntervalSupport C i 0 m₁ hfirst).vertexFinset ∪
        (cycleIntervalSupport C i m₁ m₂ hsecond).vertexFinset =
      C.vertexFinset := by
  classical
  -- The union is contained in the cycle and has the full cycle cardinality.
  have hsub :
      (cycleIntervalSupport C i 0 m₁ hfirst).vertexFinset ∪
          (cycleIntervalSupport C i m₁ m₂ hsecond).vertexFinset ⊆
        C.vertexFinset := by
    exact Finset.union_subset
      (cycleIntervalSupport_vertexFinset_subset C i 0 m₁ hfirst)
      (cycleIntervalSupport_vertexFinset_subset C i m₁ m₂ hsecond)
  have hdisjoint := cycleIntervalSupport_disjoint C i m₁ m₂ hfirst hsecond
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_union_of_disjoint hdisjoint,
    cycleIntervalSupport_vertexFinset_card,
    cycleIntervalSupport_vertexFinset_card]
  simpa [CycleSupport.vertexFinset, CyclicSupport.vertexFinset, hlength]

/-- Dividing the index of an even interval by two produces the index
of its consecutive pair. -/
private lemma evenIntervalPairIndex_lt (r : ℕ) (k : Fin (2 * r)) :
    k.1 / 2 < r := by
  classical
  -- Halving an index below `2 * r` produces an index below `r`.
  omega

/-- The pair containing an index in an interval of length `2 * r`. -/
private def evenIntervalPairIndex (r : ℕ) (k : Fin (2 * r)) : Fin r :=
  ⟨k.1 / 2, evenIntervalPairIndex_lt r k⟩

open scoped Classical in
/-- An independent set selects at most one endpoint from each edge in
an even cyclic interval partitioned into consecutive pairs. -/
private lemma evenCycleIntervalSelectedIndices_card_le
    (C : CycleSupport V) (hC : C.IsContainedIn G) (i : Fin C.length)
    (a r : ℕ) (hbound : a + 2 * r ≤ C.length)
    (s : Finset V) (hs : G.IsIndepSet s) :
    (Finset.univ.filter fun k : Fin (2 * r) ↦
      (cycleIntervalVerts C i a (2 * r) hbound) k ∈ s).card ≤ r := by
  classical
  let A : Finset (Fin (2 * r)) :=
    Finset.univ.filter fun k : Fin (2 * r) ↦
      (cycleIntervalVerts C i a (2 * r) hbound) k ∈ s
  let pairIndex : {k // k ∈ A} → Fin r := fun k ↦ evenIntervalPairIndex r k.1
  have hpairInjective : Function.Injective pairIndex := by
    intro k l hpair
    apply Subtype.ext
    apply Fin.ext
    by_contra hkl
    have hkMem : (cycleIntervalVerts C i a (2 * r) hbound) k.1 ∈ s :=
      (Finset.mem_filter.mp k.2).2
    have hlMem : (cycleIntervalVerts C i a (2 * r) hbound) l.1 ∈ s :=
      (Finset.mem_filter.mp l.2).2
    have hquot : k.1.1 / 2 = l.1.1 / 2 := by
      simpa [pairIndex, evenIntervalPairIndex] using congrArg Fin.val hpair
    have hlt : k.1.1 < l.1.1 ∨ l.1.1 < k.1.1 := by omega
    rcases hlt with hlt | hlt
    · let p : Fin r := evenIntervalPairIndex r k.1
      have hkVal : k.1.1 = 2 * p.1 := by
        dsimp [p, evenIntervalPairIndex]
        omega
      have hlVal : l.1.1 = 2 * p.1 + 1 := by
        dsimp [p, evenIntervalPairIndex]
        omega
      have hadj := hC (((finRotate C.length) ^ (a + 2 * p.1)) i)
      have hadjRotate : G.Adj
          (C.verts (((finRotate C.length) ^ (a + 2 * p.1)) i))
          (C.verts
            (finRotate C.length (((finRotate C.length) ^ (a + 2 * p.1)) i))) := by
        simpa [finRotate_apply, Fin.add_def] using hadj
      have hnext :
          finRotate C.length (((finRotate C.length) ^ (a + 2 * p.1)) i) =
            ((finRotate C.length) ^ (a + (2 * p.1 + 1))) i := by
        have hExponent : a + (2 * p.1 + 1) = (a + 2 * p.1) + 1 := by omega
        rw [hExponent, pow_succ', Equiv.Perm.mul_apply]
      have hadj' : G.Adj
          ((cycleIntervalVerts C i a (2 * r) hbound) k.1)
          ((cycleIntervalVerts C i a (2 * r) hbound) l.1) := by
        rw [hnext] at hadjRotate
        simpa [cycleIntervalVerts, hkVal, hlVal] using hadjRotate
      have hne : k.1 ≠ l.1 := by
        intro heq
        exact hkl (congrArg Fin.val heq)
      exact (hs hkMem hlMem
        ((cycleIntervalVerts C i a (2 * r) hbound).injective.ne hne)) hadj'
    · let p : Fin r := evenIntervalPairIndex r l.1
      have hlVal : l.1.1 = 2 * p.1 := by
        dsimp [p, evenIntervalPairIndex]
        omega
      have hkVal : k.1.1 = 2 * p.1 + 1 := by
        dsimp [p, evenIntervalPairIndex]
        omega
      have hadj := hC (((finRotate C.length) ^ (a + 2 * p.1)) i)
      have hadjRotate : G.Adj
          (C.verts (((finRotate C.length) ^ (a + 2 * p.1)) i))
          (C.verts
            (finRotate C.length (((finRotate C.length) ^ (a + 2 * p.1)) i))) := by
        simpa [finRotate_apply, Fin.add_def] using hadj
      have hnext :
          finRotate C.length (((finRotate C.length) ^ (a + 2 * p.1)) i) =
            ((finRotate C.length) ^ (a + (2 * p.1 + 1))) i := by
        have hExponent : a + (2 * p.1 + 1) = (a + 2 * p.1) + 1 := by omega
        rw [hExponent, pow_succ', Equiv.Perm.mul_apply]
      have hadj' : G.Adj
          ((cycleIntervalVerts C i a (2 * r) hbound) l.1)
          ((cycleIntervalVerts C i a (2 * r) hbound) k.1) := by
        rw [hnext] at hadjRotate
        simpa [cycleIntervalVerts, hkVal, hlVal] using hadjRotate
      have hne : l.1 ≠ k.1 := by
        intro heq
        exact hkl (congrArg Fin.val heq.symm)
      exact (hs hlMem hkMem
        ((cycleIntervalVerts C i a (2 * r) hbound).injective.ne hne)) hadj'
  -- The pair-index injection sends every selected interval vertex into one of the `r` pairs.
  change A.card ≤ r
  calc
    A.card = Fintype.card {k // k ∈ A} := (Fintype.card_coe A).symm
    _ ≤ Fintype.card (Fin r) :=
      Fintype.card_le_of_injective pairIndex hpairInjective
    _ = r := Fintype.card_fin r

open scoped Classical in
/-- An independent set selects at most half the vertices of an odd
cycle, rounded down. -/
private lemma oddCycleSelectedIndices_card_le
    (C : CycleSupport V) (hC : C.IsContainedIn G) (hodd : Odd C.length)
    (s : Finset V) (hs : G.IsIndepSet s) :
    (Finset.univ.filter fun i : Fin C.length ↦ C.verts i ∈ s).card ≤
      (C.length - 1) / 2 := by
  classical
  let A : Finset (Fin C.length) :=
    Finset.univ.filter fun i : Fin C.length ↦ C.verts i ∈ s
  let σ : Equiv.Perm (Fin C.length) := finRotate C.length
  have hdisjoint : Disjoint A (A.image σ) := by
    -- A selected label and the successor of another selected label cannot coincide, since that
    -- would put both endpoints of a cycle edge in the independent set.
    rw [Finset.disjoint_left]
    intro i hiA hiImage
    rcases Finset.mem_image.mp hiImage with ⟨j, hjA, hji⟩
    have hiSelected : C.verts i ∈ s := (Finset.mem_filter.mp hiA).2
    have hjSelected : C.verts j ∈ s := (Finset.mem_filter.mp hjA).2
    have hjEdge : G.Adj (C.verts j) (C.verts (σ j)) := by
      simpa [σ, finRotate_apply, Fin.add_def] using hC j
    have hji' : σ j = i := by
      simpa using hji
    have hmove : σ j ≠ j := by
      exact Equiv.Perm.mem_support.mp <| by
        simp [σ, support_finRotate_of_le
          (le_trans (by decide : 2 ≤ 3) C.length_ge_three)]
    have hji_ne : j ≠ i := by
      intro hEq
      exact hmove (hji'.trans hEq.symm)
    exact (hs hjSelected hiSelected (C.verts.injective.ne hji_ne))
      (by simpa [hji'] using hjEdge)
  have hcardUnion : A.card + (A.image σ).card ≤ C.length := by
    calc
      A.card + (A.image σ).card = (A ∪ A.image σ).card :=
        (Finset.card_union_of_disjoint hdisjoint).symm
      _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = C.length := Fintype.card_fin C.length
  have hdouble : 2 * A.card ≤ C.length := by
    simpa [Finset.card_image_of_injective _ σ.injective, two_mul] using hcardUnion
  rcases hodd.exists_bit1 with ⟨q, hq⟩
  -- Oddness turns the doubled bound into the desired floor-half bound.
  change A.card ≤ (C.length - 1) / 2
  omega

/-- The even powers shorter than half an odd cycle act injectively on
each cyclic label. -/
private lemma oddCycleEvenOrbit_injective
    (C : CycleSupport V) (q : ℕ) (hlength : C.length = 2 * q + 1)
    (i : Fin C.length) :
    Function.Injective
      (fun k : Fin q ↦ ((finRotate C.length) ^ (2 * k.1)) i) := by
  classical
  let σ : Equiv.Perm (Fin C.length) := finRotate C.length
  have hcycle : σ.IsCycle := by
    simpa [σ] using isCycle_finRotate_of_le
      (le_trans (by decide : 2 ≤ 3) C.length_ge_three)
  have hsupport : σ.support = Finset.univ := by
    simpa [σ] using support_finRotate_of_le
      (le_trans (by decide : 2 ≤ 3) C.length_ge_three)
  have hmove : σ i ≠ i := by
    exact Equiv.Perm.mem_support.mp <| by simp [hsupport]
  have horder : orderOf σ = C.length := by
    rw [hcycle.orderOf, hsupport, Finset.card_univ, Fintype.card_fin]
  intro a b hab
  have hpows : σ ^ (2 * a.1) = σ ^ (2 * b.1) := by
    apply hcycle.pow_eq_pow_iff.mpr
    exact ⟨i, hmove, by simpa [σ] using hab⟩
  have hmod : 2 * a.1 ≡ 2 * b.1 [MOD C.length] := by
    rw [← horder]
    exact pow_eq_pow_iff_modEq.mp hpows
  have hexponents : 2 * a.1 = 2 * b.1 :=
    hmod.eq_of_lt_of_lt (by omega) (by omega)
  apply Fin.ext
  omega

/-- Two points in the short even orbit cannot be cyclic successors. -/
private lemma oddCycleEvenOrbit_not_successor
    (C : CycleSupport V) (q : ℕ) (hlength : C.length = 2 * q + 1)
    (i : Fin C.length) (a b : Fin q) :
    finRotate C.length (((finRotate C.length) ^ (2 * a.1)) i) ≠
      ((finRotate C.length) ^ (2 * b.1)) i := by
  classical
  let σ : Equiv.Perm (Fin C.length) := finRotate C.length
  have hcycle : σ.IsCycle := by
    simpa [σ] using isCycle_finRotate_of_le
      (le_trans (by decide : 2 ≤ 3) C.length_ge_three)
  have hsupport : σ.support = Finset.univ := by
    simpa [σ] using support_finRotate_of_le
      (le_trans (by decide : 2 ≤ 3) C.length_ge_three)
  have hmove : σ i ≠ i := by
    exact Equiv.Perm.mem_support.mp <| by simp [hsupport]
  have horder : orderOf σ = C.length := by
    rw [hcycle.orderOf, hsupport, Finset.card_univ, Fintype.card_fin]
  intro hsuccessor
  have happly : (σ ^ (2 * a.1 + 1)) i = (σ ^ (2 * b.1)) i := by
    simpa [σ, pow_succ', Equiv.Perm.mul_apply] using hsuccessor
  have hpows : σ ^ (2 * a.1 + 1) = σ ^ (2 * b.1) := by
    apply hcycle.pow_eq_pow_iff.mpr
    exact ⟨i, hmove, happly⟩
  have hmod : 2 * a.1 + 1 ≡ 2 * b.1 [MOD C.length] := by
    rw [← horder]
    exact pow_eq_pow_iff_modEq.mp hpows
  have hexponents : 2 * a.1 + 1 = 2 * b.1 :=
    hmod.eq_of_lt_of_lt (by omega) (by omega)
  omega

open scoped Classical in
/-- The alternating maximum stable set beginning at `i` consists of
the first `q` even cyclic shifts of `i`. -/
private noncomputable def oddCycleAlternatingSet
    (C : CycleSupport V) (q : ℕ) (i : Fin C.length) : Finset V :=
  Finset.univ.image
    (fun k : Fin q ↦ C.verts (((finRotate C.length) ^ (2 * k.1)) i))

/-- An alternating odd-cycle set has exactly `q` vertices. -/
private lemma oddCycleAlternatingSet_card
    (C : CycleSupport V) (q : ℕ) (hlength : C.length = 2 * q + 1)
    (i : Fin C.length) :
    (oddCycleAlternatingSet C q i).card = q := by
  classical
  rw [oddCycleAlternatingSet]
  calc
    (Finset.univ.image
        (fun k : Fin q ↦ C.verts (((finRotate C.length) ^ (2 * k.1)) i))).card =
        (Finset.univ : Finset (Fin q)).card := by
      apply Finset.card_image_of_injective
      intro a b hab
      apply oddCycleEvenOrbit_injective C q hlength i
      exact C.verts.injective hab
    _ = q := Fintype.card_fin q

/-- Every alternating odd-cycle set is contained in the cycle support.
-/
private lemma oddCycleAlternatingSet_subset_vertexFinset
    (C : CycleSupport V) (q : ℕ) (i : Fin C.length) :
    oddCycleAlternatingSet C q i ⊆ C.vertexFinset := by
  classical
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨k, -, rfl⟩
  exact C.mem_vertexFinset_iff.mpr
    ⟨((finRotate C.length) ^ (2 * k.1)) i, rfl⟩

/-- Alternating sets are independent when the containing odd cycle is
chordless. -/
private lemma oddCycleAlternatingSet_isIndepSet
    (C : CycleSupport V) (q : ℕ) (hlength : C.length = 2 * q + 1)
    (hChordless : C.IsChordlessIn G) (i : Fin C.length) :
    G.IsIndepSet (oddCycleAlternatingSet C q i) := by
  classical
  obtain ⟨⟨_ | n, labels⟩, bound⟩ := C
  · change 3 ≤ 0 at bound
    omega
  let C : CycleSupport V := ⟨⟨n + 1, labels⟩, bound⟩
  have hlen_pos : 0 < C.length := lt_of_lt_of_le (by decide) C.length_ge_three
  rw [SimpleGraph.isIndepSet_iff]
  intro u hu v hv huv
  rcases Finset.mem_image.mp hu with ⟨a, -, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨b, -, rfl⟩
  intro hadj
  rcases hChordless.2 _ _ hadj with hab | hba
  · have hnext := (cyclicOffset_eq_one_iff
      (le_trans (by decide : 2 ≤ 3) C.length_ge_three) _ _).1 hab
    exact oddCycleEvenOrbit_not_successor C q hlength i a b hnext.symm
  · have hnext := (cyclicOffset_eq_one_iff
      (le_trans (by decide : 2 ≤ 3) C.length_ge_three) _ _).1 hba
    exact oddCycleEvenOrbit_not_successor C q hlength i b a hnext.symm

/-- The last even power on an odd cycle is the predecessor of the
starting index. -/
private lemma oddCycleEvenOrbit_endpoint_eq_prev
    (C : CycleSupport V) (q : ℕ) (hlength : C.length = 2 * q + 1)
    (i : Fin C.length) :
    ((finRotate C.length) ^ (2 * q)) i = (finRotate C.length).symm i := by
  classical
  let σ : Equiv.Perm (Fin C.length) := finRotate C.length
  have hcycle : σ.IsCycle := by
    simpa [σ] using isCycle_finRotate_of_le
      (le_trans (by decide : 2 ≤ 3) C.length_ge_three)
  have hsupport : σ.support = Finset.univ := by
    simpa [σ] using support_finRotate_of_le
      (le_trans (by decide : 2 ≤ 3) C.length_ge_three)
  have horder : orderOf σ = C.length := by
    rw [hcycle.orderOf, hsupport, Finset.card_univ, Fintype.card_fin]
  have hpow : σ ^ (2 * q + 1) = 1 := by
    have hpowLength : σ ^ C.length = 1 := by
      simpa only [← horder] using pow_orderOf_eq_one σ
    simpa only [hlength] using hpowLength
  apply (σ.eq_symm_apply).mpr
  have happly := congrArg (fun τ : Equiv.Perm (Fin C.length) ↦ τ i) hpow
  simpa [σ, pow_succ', Equiv.Perm.mul_apply] using happly

/-- Advancing a twice-shifted start through an even power agrees with
advancing the exponent by one. -/
private lemma finRotate_evenPower_shift
    (C : CycleSupport V) (i : Fin C.length) (k : ℕ) :
    ((finRotate C.length) ^ (2 * k))
        ((finRotate C.length) (finRotate C.length i)) =
      ((finRotate C.length) ^ (2 * (k + 1))) i := by
  classical
  -- Powers of the same cyclic rotation commute, so the two successor steps join the exponent.
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add,
    Equiv.Perm.mul_apply, pow_two, Equiv.Perm.mul_apply]

open scoped Classical in
/-- Adding the predecessor to one alternating set gives the same
finite set as adding the start to its two-step shift. -/
private lemma oddCycleAlternatingSet_insert_shift
    (C : CycleSupport V) (q : ℕ) (hlength : C.length = 2 * q + 1)
    (i : Fin C.length) :
    insert (C.verts ((finRotate C.length).symm i)) (oddCycleAlternatingSet C q i) =
      insert (C.verts i)
        (oddCycleAlternatingSet C q ((finRotate C.length) (finRotate C.length i))) := by
  classical
  have hqPos : 0 < q := by
    have hthree : 3 ≤ 2 * q + 1 := by simpa only [← hlength] using C.length_ge_three
    omega
  have hend := oddCycleEvenOrbit_endpoint_eq_prev C q hlength i
  ext v
  simp only [Finset.mem_insert, oddCycleAlternatingSet, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro (hprev | ⟨k, hk⟩)
    · right
      let kLast : Fin q := ⟨q - 1, by omega⟩
      refine ⟨kLast, ?_⟩
      rw [hprev]
      apply congrArg C.verts
      rw [finRotate_evenPower_shift]
      have hlast : 2 * (kLast.1 + 1) = 2 * q := by
        dsimp [kLast]
        omega
      rw [hlast, hend]
    · rcases k with ⟨_ | k, hkLt⟩
      · left
        simpa using hk.symm
      · right
        refine ⟨⟨k, by omega⟩, ?_⟩
        rw [← hk]
        exact congrArg C.verts (finRotate_evenPower_shift C i k)
  · rintro (hstart | ⟨k, hk⟩)
    · right
      let kZero : Fin q := ⟨0, hqPos⟩
      refine ⟨kZero, ?_⟩
      simpa [kZero] using hstart.symm
    · by_cases hkLast : k.1 + 1 = q
      · left
        rw [← hk]
        apply congrArg C.verts
        rw [finRotate_evenPower_shift, hkLast, hend]
      · right
        refine ⟨⟨k.1 + 1, by omega⟩, ?_⟩
        rw [← hk]
        exact congrArg C.verts (finRotate_evenPower_shift C i k.1).symm

/-- The predecessor endpoint is not already in the alternating set. -/
private lemma oddCycleAlternatingSet_prev_not_mem
    (C : CycleSupport V) (q : ℕ) (hlength : C.length = 2 * q + 1)
    (i : Fin C.length) :
    C.verts ((finRotate C.length).symm i) ∉ oddCycleAlternatingSet C q i := by
  classical
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨k, -, hk⟩
  have horbit :
      ((finRotate C.length) ^ (2 * k.1)) i =
        ((finRotate C.length) ^ (2 * q)) i := by
    rw [oddCycleEvenOrbit_endpoint_eq_prev C q hlength i]
    exact C.verts.injective hk
  have hexponents := finRotate_pow_apply_injective_below_length C i
    (a := 2 * k.1) (b := 2 * q) (by omega) (by omega) horbit
  omega

/-- The starting endpoint is omitted by the two-step shifted
alternating set. -/
private lemma oddCycleAlternatingSet_start_not_mem_shift
    (C : CycleSupport V) (q : ℕ) (hlength : C.length = 2 * q + 1)
    (i : Fin C.length) :
    C.verts i ∉
      oddCycleAlternatingSet C q ((finRotate C.length) (finRotate C.length i)) := by
  classical
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨k, -, hk⟩
  have horbit :
      ((finRotate C.length) ^ (2 * k.1 + 2)) i =
        ((finRotate C.length) ^ 0) i := by
    simpa [pow_add, pow_two, Equiv.Perm.mul_apply] using C.verts.injective hk
  have hexponents := finRotate_pow_apply_injective_below_length C i
    (a := 2 * k.1 + 2) (b := 0) (by omega) (by omega) horbit
  omega

open scoped Classical in
/-- Exchanging one endpoint between equally completed supports changes
their indicators by the corresponding coordinate difference. -/
private lemma stableSetIndicator_sub_eq_single_sub_single
    {A B : Finset V} {a b : V}
    (hab : a ≠ b) (haA : a ∈ A) (haB : a ∉ B) (hbA : b ∉ A) (hbB : b ∈ B)
    (hinsert : insert b A = insert a B) :
    stableSetIndicator A - stableSetIndicator B = Pi.single a 1 - Pi.single b 1 := by
  classical
  ext v
  by_cases hva : v = a
  · subst v
    simp [stableSetIndicator, haA, haB, hab]
  · by_cases hvb : v = b
    · subst v
      simp [stableSetIndicator, hbA, hbB, hab]
    · have hmem : v ∈ A ↔ v ∈ B := by
        have := Finset.ext_iff.mp hinsert v
        simpa [hva, hvb] using this
      simp [stableSetIndicator, Pi.single_apply, hva, hvb, hmem]

open scoped Classical in
/-- Shifting an alternating set by two changes its indicator by the
start-minus-predecessor coordinate difference. -/
private lemma oddCycleAlternatingSet_indicator_sub_shift
    (C : CycleSupport V) (q : ℕ) (hlength : C.length = 2 * q + 1)
    (i : Fin C.length) :
    stableSetIndicator (oddCycleAlternatingSet C q i) -
        stableSetIndicator
          (oddCycleAlternatingSet C q
            ((finRotate C.length) (finRotate C.length i))) =
      Pi.single (C.verts i) 1 -
        Pi.single (C.verts ((finRotate C.length).symm i)) 1 := by
  classical
  have hqPos : 0 < q := by
    have hthree : 3 ≤ 2 * q + 1 := by simpa only [← hlength] using C.length_ge_three
    omega
  have hstart : C.verts i ∈ oddCycleAlternatingSet C q i := by
    rw [oddCycleAlternatingSet, Finset.mem_image]
    let kZero : Fin q := ⟨0, hqPos⟩
    exact ⟨kZero, Finset.mem_univ _, by simp [kZero]⟩
  have hprev :
      C.verts ((finRotate C.length).symm i) ∈
        oddCycleAlternatingSet C q
          ((finRotate C.length) (finRotate C.length i)) := by
    have hinsert := oddCycleAlternatingSet_insert_shift C q hlength i
    have hleft :
        C.verts ((finRotate C.length).symm i) ∈
          insert (C.verts ((finRotate C.length).symm i))
            (oddCycleAlternatingSet C q i) := Finset.mem_insert_self _ _
    rw [hinsert] at hleft
    rcases Finset.mem_insert.mp hleft with hEq | hmem
    · have hmove : finRotate C.length i ≠ i := by
        exact Equiv.Perm.mem_support.mp <| by
          simp [support_finRotate_of_le (le_trans (by decide : 2 ≤ 3) C.length_ge_three)]
      have hprevNe :
          C.verts ((finRotate C.length).symm i) ≠ C.verts i := by
        apply C.verts.injective.ne
        intro hidx
        have hfixed := congrArg (finRotate C.length) hidx
        have hfixed' : i = finRotate C.length i := by
          simpa only [Equiv.apply_symm_apply] using hfixed
        exact hmove hfixed'.symm
      exact False.elim (hprevNe hEq)
    · exact hmem
  have hne : C.verts i ≠ C.verts ((finRotate C.length).symm i) := by
    apply C.verts.injective.ne
    intro hEq
    have hfixed := congrArg (finRotate C.length) hEq
    have hmove : finRotate C.length i ≠ i := by
      exact Equiv.Perm.mem_support.mp <| by
        simp [support_finRotate_of_le (le_trans (by decide : 2 ≤ 3) C.length_ge_three)]
    have hfixed' : finRotate C.length i = i := by
      simpa only [Equiv.apply_symm_apply] using hfixed
    exact hmove hfixed'
  exact stableSetIndicator_sub_eq_single_sub_single hne hstart
    (oddCycleAlternatingSet_start_not_mem_shift C q hlength i)
    (oddCycleAlternatingSet_prev_not_mem C q hlength i) hprev
    (oddCycleAlternatingSet_insert_shift C q hlength i)

/-- Every alternating set of an odd chordless cycle lies on its
odd-cycle equality face. -/
private lemma stableSetIndicator_oddCycleAlternatingSet_mem_face
    (C : CycleSupport V) (q : ℕ) (hlength : C.length = 2 * q + 1)
    (hChordless : C.IsChordlessIn G) (i : Fin C.length) :
    stableSetIndicator (oddCycleAlternatingSet C q i) ∈ SimpleGraph.oddCycleFace G C := by
  classical
  have hsub := oddCycleAlternatingSet_subset_vertexFinset C q i
  rw [SimpleGraph.mem_oddCycleFace_iff]
  refine ⟨⟨stableSetIndicator_mem_stableSetPolytope (G := G)
    (oddCycleAlternatingSet_isIndepSet (G := G) C q hlength hChordless i), ?_⟩, ?_⟩
  · rw [mem_zero_outside_iff]
    intro v hv
    exact stableSetIndicator_of_notMem (fun hmem ↦ hv (hsub hmem))
  · rw [support_sum_indicator_eq_card hsub, oddCycleAlternatingSet_card C q hlength i,
      odd_cycle_inequality_rhs_eq, hlength]
    norm_num

/-- Alternating tight sets span the full supported zero-sum direction
of a chordless odd cycle. -/
private theorem oddCycleFaceSpansSupportedZeroSum
    (C : CycleSupport V) (hodd : Odd C.length) (hChordless : C.IsChordlessIn G) :
    (SimpleGraph.oddCycleFace G C).Nonempty ∧
      Pi.spanSubset ℝ (↑C.vertexFinset : Set V) ⊓
          LinearMap.ker
            (stableSetDotProductLinearMap (stableSetIndicator C.vertexFinset)) ≤
        (affineSpan ℝ (SimpleGraph.oddCycleFace G C)).direction := by
  classical
  obtain ⟨⟨_ | n, labels⟩, bound⟩ := C
  · change 3 ≤ 0 at bound
    omega
  let C : CycleSupport V := ⟨⟨n + 1, labels⟩, bound⟩
  rcases hodd.exists_bit1 with ⟨q, hlength⟩
  have hlen_pos : 0 < C.length := lt_of_lt_of_le (by decide) C.length_ge_three
  let σ : Equiv.Perm (Fin C.length) := finRotate C.length
  let τ : Equiv.Perm (Fin C.length) := σ⁻¹
  have hcycle : σ.IsCycle := by
    simpa [σ] using isCycle_finRotate_of_le
      (le_trans (by decide : 2 ≤ 3) C.length_ge_three)
  have hsupport : σ.support = Finset.univ := by
    simpa [σ] using support_finRotate_of_le
      (le_trans (by decide : 2 ≤ 3) C.length_ge_three)
  have hτCycle : τ.IsCycle := by
    simpa [τ] using hcycle.inv
  have hτSupport : τ.support = Finset.univ := by
    simpa [τ, Equiv.Perm.support_inv] using hsupport
  have hpoint : ∀ i,
      stableSetIndicator (oddCycleAlternatingSet C q i) ∈ SimpleGraph.oddCycleFace G C :=
    stableSetIndicator_oddCycleAlternatingSet_mem_face
      (G := G) C q hlength hChordless
  have hsteps : ∀ i,
      (Pi.single (C.verts i) (1 : ℝ) - Pi.single (C.verts (τ i)) 1 : V → ℝ) ∈
        (affineSpan ℝ (SimpleGraph.oddCycleFace G C)).direction := by
    intro i
    have hleft := subset_affineSpan ℝ (SimpleGraph.oddCycleFace G C) (hpoint i)
    have hright := subset_affineSpan ℝ (SimpleGraph.oddCycleFace G C)
      (hpoint ((finRotate C.length) (finRotate C.length i)))
    have hvsub := AffineSubspace.vsub_mem_direction hleft hright
    rw [vsub_eq_sub, oddCycleAlternatingSet_indicator_sub_shift C q hlength i] at hvsub
    simpa [τ, σ] using hvsub
  refine ⟨⟨stableSetIndicator (oddCycleAlternatingSet C q 0), hpoint 0⟩, ?_⟩
  simpa [CycleSupport.vertexFinset, CyclicSupport.vertexFinset] using
    supportedZeroSum_le_of_cyclicSteps C.verts τ 0
      (affineSpan ℝ (SimpleGraph.oddCycleFace G C)).direction hτCycle hτSupport hsteps

/-- A chord whose forward arc has even edge length forces an
additional independent equality on the odd-cycle face, so that face cannot be a facet. -/
private theorem oddCycleFacet_not_of_evenChord
    (C : CycleSupport V) (hC : C.IsContainedIn G) (i : Fin C.length)
    (p r : ℕ) (hp : 0 < p) (hr : 0 < r)
    (hlength : C.length = 2 * p + 2 * r + 1)
    (hchord : G.Adj (C.verts i)
      (C.verts (((finRotate C.length) ^ (2 * p)) i))) :
    ¬ IsFacetOf
      ((stableSetPolytope G) ∩ zero_outside C.vertexFinset)
      (SimpleGraph.oddCycleFace G C) := by
  classical
  have hArcBound : 2 * p + 1 ≤ C.length := by omega
  have hArcTwo : 2 ≤ 2 * p := by omega
  have hTailBound : (2 * p + 1) + 2 * r ≤ C.length := by omega
  have hFirstBound : 0 + (2 * p + 1) ≤ C.length := by omega
  let A : CycleSupport V :=
    chordArcCycleSupport C i (2 * p) hArcBound hArcTwo
  let U : CyclicSupport V :=
    cycleIntervalSupport C i (2 * p + 1) (2 * r) hTailBound
  let T : Finset V := A.vertexFinset
  let R : Finset V := U.vertexFinset
  have hArcContained : A.IsContainedIn G := by
    -- The original path supplies all interval edges and the given chord closes the last edge.
    exact chordArcCycleSupport_isContained (G := G) C hC i (2 * p)
      hArcBound hArcTwo hchord
  have hArcOdd : Odd A.length := by
    refine ⟨p, ?_⟩
    simp [A, chordArcCycleSupport, two_mul]
  have hDisjoint : Disjoint T R := by
    -- The arc occupies exponents `0,…,2p`, and the tail occupies the remaining exponents.
    simpa [T, R, A, U, chordArcCycleSupport, cycleIntervalSupport, CycleSupport.vertexFinset] using
      cycleIntervalSupport_disjoint C i (2 * p + 1) (2 * r)
        hFirstBound hTailBound
  have hPartitionLength : C.length = (2 * p + 1) + 2 * r := by omega
  have hPartition : T ∪ R = C.vertexFinset := by
    simpa [T, R, A, U, chordArcCycleSupport, cycleIntervalSupport, CycleSupport.vertexFinset] using
      cycleIntervalSupport_union_eq_vertexFinset C i (2 * p + 1) (2 * r)
        hFirstBound hTailBound hPartitionLength
  have hTValid : ∀ ⦃x : V → ℝ⦄, x ∈ (stableSetPolytope G) → T.sum x ≤ p := by
    intro x hx
    have hdot : stableSetIndicator T ⬝ᵥ x ≤ (p : ℝ) := by
      apply dotProduct_le_of_mem_stableSetPolytope (G := G) (x := x) _ hx
      intro s hs
      rw [stableSetIndicator_dotProduct]
      have hcard := oddCycleSelectedIndices_card_le (G := G) A hArcContained hArcOdd s hs
      have hTSupport : T = A.toCyclicSupport.vertexFinset := rfl
      rw [hTSupport, cyclicSupport_sum_indicator_eq_card]
      have hhalf : (A.length - 1) / 2 = p := by
        simp [A, chordArcCycleSupport]
      rw [hhalf] at hcard
      exact_mod_cast hcard
    simpa [stableSetIndicator_dotProduct] using hdot
  have hRValid : ∀ ⦃x : V → ℝ⦄, x ∈ (stableSetPolytope G) → R.sum x ≤ r := by
    intro x hx
    have hdot : stableSetIndicator R ⬝ᵥ x ≤ (r : ℝ) := by
      apply dotProduct_le_of_mem_stableSetPolytope (G := G) (x := x) _ hx
      intro s hs
      rw [stableSetIndicator_dotProduct]
      have hRSupport : R = U.vertexFinset := rfl
      rw [hRSupport, cyclicSupport_sum_indicator_eq_card]
      exact_mod_cast evenCycleIntervalSelectedIndices_card_le
        (G := G) C hC i (2 * p + 1) r hTailBound s hs
    simpa [stableSetIndicator_dotProduct] using hdot
  intro hFacet
  rcases (isFacetOf_iff.mp hFacet) with ⟨hfaceNonempty, -, hfacetRank⟩
  obtain ⟨x₀, hx₀⟩ := hfaceNonempty
  have hlevel : ∀ ⦃x : V → ℝ⦄, x ∈ SimpleGraph.oddCycleFace G C → T.sum x = p := by
    intro x hx
    have hxStab : x ∈ (stableSetPolytope G) := hx.1.1
    have hTle := hTValid hxStab
    have hRle := hRValid hxStab
    have hsum : T.sum x + R.sum x = C.vertexFinset.sum x := by
      rw [← Finset.sum_union hDisjoint, hPartition]
    have hhalf : (C.length - 1) / 2 = p + r := by omega
    have htotal : C.vertexFinset.sum x = (p + r : ℕ) := by
      rw [hx.2, odd_cycle_inequality_rhs_eq, hhalf]
    rw [htotal] at hsum
    norm_num at hTle hRle hsum
    linarith
  have hsecondary :
      (affineSpan ℝ (SimpleGraph.oddCycleFace G C)).direction ≤
        LinearMap.ker
          (stableSetDotProductLinearMap (stableSetIndicator T)) := by
    let L := stableSetDotProductLinearMap (stableSetIndicator T)
    let A := AffineSubspace.mk' x₀ (LinearMap.ker L)
    have hsub : SimpleGraph.oddCycleFace G C ⊆ A := by
      intro x hx
      change x ∈ AffineSubspace.mk' x₀ (LinearMap.ker L)
      rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub]
      simp [L, stableSetDotProductLinearMap_apply, stableSetIndicator_dotProduct,
        hlevel hx, hlevel hx₀]
    have hspan : affineSpan ℝ (SimpleGraph.oddCycleFace G C) ≤ A := affineSpan_le.2 hsub
    simpa [A, L] using AffineSubspace.direction_le hspan
  have hsupportNonempty : C.vertexFinset.Nonempty := by
    exact ⟨C.verts i, C.mem_vertexFinset_iff.mpr ⟨i, rfl⟩⟩
  let D : Submodule ℝ (V → ℝ) :=
    Pi.spanSubset ℝ (↑C.vertexFinset : Set V) ⊓
      LinearMap.ker
        (stableSetDotProductLinearMap (stableSetIndicator C.vertexFinset))
  have hupper : (affineSpan ℝ (SimpleGraph.oddCycleFace G C)).direction ≤ D := by
    exact equalitySliceDirection_le_supportZeroSum C.vertexFinset ((stableSetPolytope G))
      (odd_cycle_inequality_rhs C) x₀ hx₀.2
  have hfaceRank :
      Module.finrank ℝ (affineSpan ℝ (SimpleGraph.oddCycleFace G C)).direction =
        C.vertexFinset.card - 1 := by
    have hambientRank := SimpleGraph.finrank_supportedStableSetPolytope (G := G) C.vertexFinset
    omega
  have hDRank : Module.finrank ℝ D = C.vertexFinset.card - 1 := by
    exact supportRestrictedZeroSum_finrank C.vertexFinset hsupportNonempty
  have hDirection : (affineSpan ℝ (SimpleGraph.oddCycleFace G C)).direction = D := by
    exact Submodule.eq_of_le_of_finrank_eq hupper (hfaceRank.trans hDRank.symm)
  have hTNonempty : 0 < 2 * p + 1 := by omega
  have hRNonempty : 0 < 2 * r := by omega
  let kT : Fin (2 * p + 1) := ⟨0, hTNonempty⟩
  let kR : Fin (2 * r) := ⟨0, hRNonempty⟩
  let a : V := C.verts i
  let b : V := C.verts (((finRotate C.length) ^ (2 * p + 1)) i)
  have haT : a ∈ T := by
    dsimp only [T, A]
    rw [CycleSupport.mem_vertexFinset_iff]
    refine ⟨kT, ?_⟩
    change C.verts (((finRotate C.length) ^ 0) i) = C.verts i
    simp
  have hbR : b ∈ R := by
    dsimp only [R, U]
    rw [CyclicSupport.mem_vertexFinset_iff]
    refine ⟨kR, ?_⟩
    change C.verts (((finRotate C.length) ^ ((2 * p + 1) + 0)) i) =
      C.verts (((finRotate C.length) ^ (2 * p + 1)) i)
    simp
  have hbT : b ∉ T := fun hb ↦ Finset.disjoint_left.mp hDisjoint hb hbR
  have haS : a ∈ C.vertexFinset := hPartition ▸ Finset.mem_union_left R haT
  have hbS : b ∈ C.vertexFinset := hPartition ▸ Finset.mem_union_right T hbR
  have hab : a ≠ b := by
    intro habEq
    have hzeroLt : 0 < C.length := by omega
    have htailLt : 2 * p + 1 < C.length := by omega
    have horbitEq :
        ((finRotate C.length) ^ 0) i =
          ((finRotate C.length) ^ (2 * p + 1)) i := by
      simpa [a, b] using C.verts.injective habEq
    have hpowers := finRotate_pow_apply_injective_below_length C i
      (a := 0) (b := 2 * p + 1) hzeroLt htailLt horbitEq
    omega
  let w : V → ℝ := Pi.single a 1 - Pi.single b 1
  have hwD : w ∈ D := by
    refine ⟨?_, ?_⟩
    · change w ∈ Pi.spanSubset ℝ (↑C.vertexFinset : Set V)
      rw [Pi.mem_spanSubset_iff]
      intro v hv
      have hva : v ≠ a := fun hva ↦ hv (hva ▸ haS)
      have hvb : v ≠ b := fun hvb ↦ hv (hvb ▸ hbS)
      simp [w, Pi.single_apply, hva, hvb]
    · change w ∈
        LinearMap.ker
          (stableSetDotProductLinearMap (stableSetIndicator C.vertexFinset))
      rw [LinearMap.mem_ker, stableSetDotProductLinearMap_apply,
        stableSetIndicator_dotProduct]
      simp [w, haS, hbS, hab]
  have hwDirection : w ∈ (affineSpan ℝ (SimpleGraph.oddCycleFace G C)).direction := by
    rw [hDirection]
    exact hwD
  have hwKernel := LinearMap.mem_ker.mp (hsecondary hwDirection)
  have hwEval :
      stableSetDotProductLinearMap (stableSetIndicator T) w = 1 := by
    rw [stableSetDotProductLinearMap_apply, stableSetIndicator_dotProduct]
    simp [w, haT, hbT, hab]
  linarith

open scoped Classical in
/-- An independent set in an induced antihole selects at most two
cyclic labels. -/
private lemma antiholeSelectedIndices_card_le_two
    (H : AntiholeSupport V) (hInd : H.IsInducedIn G)
    (s : Finset V) (hs : G.IsIndepSet s) :
    (Finset.univ.filter fun i : Fin H.length ↦ H.verts i ∈ s).card ≤ 2 := by
  classical
  obtain ⟨⟨_ | n, labels⟩, bound⟩ := H
  · change 5 ≤ 0 at bound
    omega
  let H : AntiholeSupport V := ⟨⟨n + 1, labels⟩, bound⟩
  have hlen_pos : 0 < H.length := lt_of_lt_of_le (by decide) H.length_ge_five
  let A : Finset (Fin H.length) :=
    Finset.univ.filter fun i : Fin H.length ↦ H.verts i ∈ s
  by_contra hcard
  have hthree : 2 < A.card := Nat.lt_of_not_ge hcard
  rcases Finset.two_lt_card_iff.mp hthree with
    ⟨a, b, c, haA, hbA, hcA, hab, hac, hbc⟩
  have hselected : ∀ ⦃i : Fin H.length⦄, i ∈ A → H.verts i ∈ s := by
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  have hconsecutive : ∀ ⦃i j : Fin H.length⦄, i ∈ A → j ∈ A → i ≠ j →
      j = finRotate H.length i ∨ i = finRotate H.length j := by
    intro i j hiA hjA hij
    have hnotAdj : ¬ G.Adj (H.verts i) (H.verts j) :=
      hs (hselected hiA) (hselected hjA) (H.verts.injective.ne hij)
    have hsmall : Fin.cyclicOffset i j < 2 ∨ Fin.cyclicOffset j i < 2 := by
      by_contra hlarge
      push Not at hlarge
      exact hnotAdj ((hInd i j).2 ⟨hij, hlarge.1, hlarge.2⟩)
    rcases hsmall with hijSmall | hjiSmall
    · left
      apply (cyclicOffset_eq_one_iff (m := H.length)
        (le_trans (by decide : 2 ≤ 5) H.length_ge_five) i j).1
      have hnonzero : Fin.cyclicOffset i j ≠ 0 := by
        simpa [cyclicOffset_eq_zero_iff] using hij
      omega
    · right
      apply (cyclicOffset_eq_one_iff (m := H.length)
        (le_trans (by decide : 2 ≤ 5) H.length_ge_five) j i).1
      have hnonzero : Fin.cyclicOffset j i ≠ 0 := by
        simpa [cyclicOffset_eq_zero_iff] using hij.symm
      omega
  rcases hconsecutive haA hbA hab with habNext | hbaNext
  · rcases hconsecutive haA hcA hac with hacNext | hcaNext
    · exact hbc (habNext.trans hacNext.symm)
    · have hbSecond : b = (finRotate H.length) ((finRotate H.length) c) := by
        calc
          b = finRotate H.length a := habNext
          _ = finRotate H.length (finRotate H.length c) := congrArg _ hcaNext
      have hoffsets := cyclicOffset_secondSuccessor_ge_two H.length_ge_five c
      have hbc' : (finRotate H.length) ((finRotate H.length) c) ≠ c := by
        simpa only [← hbSecond] using hbc
      have hbcAdj : G.Adj (H.verts b) (H.verts c) := by
        rw [hbSecond]
        exact (hInd _ _).2 ⟨hbc', hoffsets.1, hoffsets.2⟩
      exact (hs (hselected hbA) (hselected hcA) (H.verts.injective.ne hbc)) hbcAdj
  · rcases hconsecutive haA hcA hac with hacNext | hcaNext
    · have hcSecond : c = (finRotate H.length) ((finRotate H.length) b) := by
        calc
          c = finRotate H.length a := hacNext
          _ = finRotate H.length (finRotate H.length b) := congrArg _ hbaNext
      have hoffsets := cyclicOffset_secondSuccessor_ge_two H.length_ge_five b
      have hbc' : b ≠ (finRotate H.length) ((finRotate H.length) b) := by
        simpa only [← hcSecond] using hbc
      have hbcAdj : G.Adj (H.verts b) (H.verts c) := by
        rw [hcSecond]
        exact (hInd _ _).2 ⟨hbc', hoffsets.2, hoffsets.1⟩
      exact (hs (hselected hbA) (hselected hcA) (H.verts.injective.ne hbc)) hbcAdj
    · apply hbc
      exact (finRotate H.length).injective (hbaNext.symm.trans hcaNext)

open scoped Classical in
/-- The consecutive pair beginning at `i` is a canonical tight
stable set for the antihole inequality. -/
private noncomputable def antiholeTightPair
    (H : AntiholeSupport V) (i : Fin H.length) : Finset V :=
  {H.verts i, H.verts (finRotate H.length i)}

/-- A consecutive labelled pair in an induced antihole is independent.
-/
private lemma antiholeTightPair_isIndepSet
    (H : AntiholeSupport V) (hInd : H.IsInducedIn G) (i : Fin H.length) :
    G.IsIndepSet (antiholeTightPair H i) := by
  classical
  obtain ⟨⟨_ | n, labels⟩, bound⟩ := H
  · change 5 ≤ 0 at bound
    omega
  let H : AntiholeSupport V := ⟨⟨n + 1, labels⟩, bound⟩
  have hlen_pos : 0 < H.length := lt_of_lt_of_le (by decide) H.length_ge_five
  have hmove : finRotate H.length i ≠ i := by
    exact Equiv.Perm.mem_support.mp <| by
      simp [support_finRotate_of_le (le_trans (by decide : 2 ≤ 5) H.length_ge_five)]
  have hoffset : Fin.cyclicOffset i (finRotate H.length i) = 1 :=
    (cyclicOffset_eq_one_iff
      (le_trans (by decide : 2 ≤ 5) H.length_ge_five) i _).2 rfl
  have hnotAdj : ¬ G.Adj (H.verts i) (H.verts (finRotate H.length i)) := by
    rw [hInd]
    intro h
    omega
  rw [SimpleGraph.isIndepSet_iff]
  intro u hu v hv huv
  simp only [antiholeTightPair, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl
  · rcases hv with rfl | rfl
    · exact G.loopless.irrefl _
    · exact hnotAdj
  · rcases hv with rfl | rfl
    · simpa [SimpleGraph.adj_comm] using hnotAdj
    · exact G.loopless.irrefl _

/-- Every consecutive antihole pair lies on the equality face. -/
private lemma stableSetIndicator_antiholeTightPair_mem_face
    (H : AntiholeSupport V) (hInd : H.IsInducedIn G) (i : Fin H.length) :
    stableSetIndicator (antiholeTightPair H i) ∈ SimpleGraph.antiholeFace G H := by
  classical
  have hmove : finRotate H.length i ≠ i := by
    exact Equiv.Perm.mem_support.mp <| by
      simp [support_finRotate_of_le (le_trans (by decide : 2 ≤ 5) H.length_ge_five)]
  have hsub : antiholeTightPair H i ⊆ H.vertexFinset := by
    intro v hv
    simp only [antiholeTightPair, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact H.mem_vertexFinset_iff.mpr ⟨i, rfl⟩
    · exact H.mem_vertexFinset_iff.mpr ⟨finRotate H.length i, rfl⟩
  rw [SimpleGraph.mem_antiholeFace_iff]
  refine ⟨⟨stableSetIndicator_mem_stableSetPolytope (G := G)
    (antiholeTightPair_isIndepSet (G := G) H hInd i), ?_⟩, ?_⟩
  · rw [mem_zero_outside_iff]
    intro v hv
    exact stableSetIndicator_of_notMem (fun hmem ↦ hv (hsub hmem))
  · rw [support_sum_indicator_eq_card hsub]
    have hverts : H.verts i ≠ H.verts (finRotate H.length i) :=
      H.verts.injective.ne hmove.symm
    rw [antiholeTightPair, Finset.card_pair hverts]
    norm_num

open scoped Classical in
/-- Shifting a consecutive antihole pair once changes its indicator by
the step-two coordinate difference. -/
private lemma antiholeTightPair_indicator_sub_shift
    (H : AntiholeSupport V) (i : Fin H.length) :
    stableSetIndicator (antiholeTightPair H i) -
        stableSetIndicator (antiholeTightPair H (finRotate H.length i)) =
      Pi.single (H.verts i) 1 -
        Pi.single (H.verts ((finRotate H.length) (finRotate H.length i))) 1 := by
  classical
  have hmove : finRotate H.length i ≠ i := by
    exact Equiv.Perm.mem_support.mp <| by
      simp [support_finRotate_of_le (le_trans (by decide : 2 ≤ 5) H.length_ge_five)]
  have hmoveNext :
      finRotate H.length (finRotate H.length i) ≠ finRotate H.length i := by
    exact (finRotate H.length).injective.ne hmove
  unfold antiholeTightPair
  rw [stableSetIndicator_pair_of_ne (H.verts.injective.ne hmove.symm),
    stableSetIndicator_pair_of_ne (H.verts.injective.ne hmoveNext.symm)]
  abel

/-- Consecutive tight pairs span the full supported zero-sum direction
of an induced odd antihole. -/
private theorem antiholeFaceSpansSupportedZeroSum
    (H : AntiholeSupport V) (hodd : Odd H.length) (hInd : H.IsInducedIn G) :
    (SimpleGraph.antiholeFace G H).Nonempty ∧
      Pi.spanSubset ℝ (↑H.vertexFinset : Set V) ⊓
          LinearMap.ker
            (stableSetDotProductLinearMap (stableSetIndicator H.vertexFinset)) ≤
        (affineSpan ℝ (SimpleGraph.antiholeFace G H)).direction := by
  classical
  obtain ⟨⟨_ | n, labels⟩, bound⟩ := H
  · change 5 ≤ 0 at bound
    omega
  let H : AntiholeSupport V := ⟨⟨n + 1, labels⟩, bound⟩
  have hlen_pos : 0 < H.length := lt_of_lt_of_le (by decide) H.length_ge_five
  let σ : Equiv.Perm (Fin H.length) := finRotate H.length
  let τ : Equiv.Perm (Fin H.length) := σ ^ 2
  have hcycle : σ.IsCycle := by
    simpa [σ] using isCycle_finRotate_of_le
      (le_trans (by decide : 2 ≤ 5) H.length_ge_five)
  have hsupport : σ.support = Finset.univ := by
    simpa [σ] using support_finRotate_of_le
      (le_trans (by decide : 2 ≤ 5) H.length_ge_five)
  have horder : orderOf σ = H.length := by
    rw [hcycle.orderOf, hsupport, Finset.card_univ, Fintype.card_fin]
  have hτCycle : τ.IsCycle := by
    apply (hcycle.pow_iff).2
    rw [horder]
    exact Nat.coprime_two_left.mpr hodd
  have hτSupport : τ.support = Finset.univ := by
    dsimp [τ]
    have htwo : 2 < orderOf σ := by
      rw [horder]
      exact lt_of_lt_of_le (by decide : 2 < 5) H.length_ge_five
    rw [hcycle.support_pow_of_pos_of_lt_orderOf (by decide : 0 < 2) htwo, hsupport]
  have hpoint : ∀ i, stableSetIndicator (antiholeTightPair H i) ∈ SimpleGraph.antiholeFace G H :=
    stableSetIndicator_antiholeTightPair_mem_face (G := G) H hInd
  have hsteps : ∀ i,
      (Pi.single (H.verts i) (1 : ℝ) - Pi.single (H.verts (τ i)) 1 : V → ℝ) ∈
        (affineSpan ℝ (SimpleGraph.antiholeFace G H)).direction := by
    intro i
    have hleft := subset_affineSpan ℝ (SimpleGraph.antiholeFace G H) (hpoint i)
    have hright := subset_affineSpan ℝ (SimpleGraph.antiholeFace G H)
      (hpoint (finRotate H.length i))
    have hvsub := AffineSubspace.vsub_mem_direction hleft hright
    rw [vsub_eq_sub, antiholeTightPair_indicator_sub_shift H i] at hvsub
    simpa [τ, σ, pow_two, Equiv.Perm.mul_apply] using hvsub
  refine ⟨⟨stableSetIndicator (antiholeTightPair H 0), hpoint 0⟩, ?_⟩
  simpa [AntiholeSupport.vertexFinset, CyclicSupport.vertexFinset] using
    supportedZeroSum_le_of_cyclicSteps H.verts τ 0
      (affineSpan ℝ (SimpleGraph.antiholeFace G H)).direction hτCycle hτSupport hsteps

end FacetCombinatorialHelpers

section FacetStatements

variable [Fintype V]

/-- For a clique `K` of `G`, the clique inequality `∑_{v ∈ K} x_v ≤ 1` cuts
out a facet of `(stableSetPolytope G)` if and only if `K` is a maximal clique. -/
theorem SimpleGraph.isFacetOf_cliqueFace_iff_maximal
    [Nonempty V] (K : Finset V) (hK : G.IsClique K) :
    IsFacetOf (stableSetPolytope G) (SimpleGraph.cliqueFace G K) ↔
      Maximal G.IsClique K := by
  classical
  constructor
  · intro hFacet
    by_contra hmax
    have hmono :
        ∀ ⦃s t : Set V⦄, G.IsClique t → s ⊆ t → G.IsClique s := by
      intro s t ht hst
      exact ht.subset hst
    rcases Set.exists_insert_of_not_maximal (P := G.IsClique) hmono hK hmax with
      ⟨v, hvK, hK'⟩
    have hK'fin : G.IsClique (insert v K : Finset V) := by
      simpa using hK'
    have hsubset_coord :
        SimpleGraph.cliqueFace G K ⊆ SimpleGraph.coordinateZeroFace G v := by
      intro x hx
      rcases (SimpleGraph.mem_cliqueFace_iff G K x).1 hx with ⟨hxStab, hxK⟩
      have hK'le : (insert v K).sum x ≤ 1 :=
        clique_sum_le_one_on_stableSetPolytope G (insert v K) hK'fin x hxStab
      have hxv_nonneg : 0 ≤ x v :=
        coordinateNonneg_on_stableSetPolytope (G := G) v hxStab
      have hxv_zero : x v = 0 := by
        rw [Finset.sum_insert hvK] at hK'le
        linarith
      exact (SimpleGraph.mem_coordinateZeroFace_iff G v x).2 ⟨hxStab, hxv_zero⟩
    have hcoordFacet : IsFacetOf (stableSetPolytope G) (SimpleGraph.coordinateZeroFace G v) :=
      SimpleGraph.isFacetOf_coordinateZeroFace (G := G) v
    have hpoly_dim :
        Module.finrank ℝ (affineSpan ℝ (stableSetPolytope G)).direction = Fintype.card V := by
      rw [affineSpan_stableSetPolytope_eq_top (G := G), AffineSubspace.direction_top,
        finrank_top, Module.finrank_fintype_fun_eq_card]
    have hEq :
        SimpleGraph.cliqueFace G K = SimpleGraph.coordinateZeroFace G v :=
      facet_eq_of_subset (V := V) (hP_dim := hpoly_dim) hFacet hcoordFacet hsubset_coord
    have hzero_coord : (0 : V → ℝ) ∈ SimpleGraph.coordinateZeroFace G v := by
      rw [SimpleGraph.mem_coordinateZeroFace_iff]
      refine ⟨?_, by simp⟩
      have h0 : stableSetIndicator (∅ : Finset V) ∈ (stableSetPolytope G) :=
        stableSetIndicator_mem_stableSetPolytope (G := G) (by simp)
      simpa [stableSetIndicator_empty] using h0
    have hzero_face : (0 : V → ℝ) ∈ SimpleGraph.cliqueFace G K := by
      simpa [hEq] using hzero_coord
    have hsum_zero : K.sum (0 : V → ℝ) = 1 :=
      (SimpleGraph.mem_cliqueFace_iff G K 0).1 hzero_face |>.2
    simp at hsum_zero
  · intro hmax
    let F : Set (V → ℝ) := SimpleGraph.cliqueFace G K
    let c : V → ℝ := stableSetIndicator K
    have hvalid : ∀ ⦃x : V → ℝ⦄, x ∈ (stableSetPolytope G) → c ⬝ᵥ x ≤ 1 := by
      intro x hx
      simpa [c, stableSetIndicator_dotProduct] using
        clique_sum_le_one_on_stableSetPolytope G K hK x hx
    obtain ⟨W, hW_indep, hW_tight, hW_affine⟩ :=
      maximalCliqueWitnessFamily (G := G) hmax
    have hF_nonempty : F.Nonempty := by
      refine ⟨stableSetIndicator (W (Classical.choice ‹Nonempty V›)), ?_⟩
      rw [SimpleGraph.mem_cliqueFace_iff]
      refine ⟨stableSetIndicator_mem_stableSetPolytope (G := G) (hW_indep _), ?_⟩
      simpa using hW_tight _
    have hF_exposed : IsExposed ℝ (stableSetPolytope G) F := by
      obtain ⟨v0⟩ := ‹Nonempty V›
      have hx0 : stableSetIndicator (W v0) ∈ (stableSetPolytope G) :=
        stableSetIndicator_mem_stableSetPolytope (G := G) (hW_indep v0)
      have hx0_eq : c ⬝ᵥ stableSetIndicator (W v0) = 1 := by
        simpa [c, stableSetIndicator_dotProduct] using hW_tight v0
      have hEq :
          F = {x : V → ℝ | x ∈ (stableSetPolytope G) ∧ c ⬝ᵥ x = 1} := by
        ext x
        simp [F, c, stableSetIndicator_dotProduct]
      rw [hEq]
      exact equalitySetIsExposed hvalid hx0 hx0_eq
    have hface_dim_lower :
        Fintype.card V - 1 ≤ Module.finrank ℝ (affineSpan ℝ F).direction := by
      let p : V → V → ℝ := fun v ↦ stableSetIndicator (W v)
      have hp_mem : Set.range p ⊆ F := by
        intro x hx
        rcases hx with ⟨v, rfl⟩
        rw [SimpleGraph.mem_cliqueFace_iff]
        refine ⟨stableSetIndicator_mem_stableSetPolytope (G := G) (hW_indep v), ?_⟩
        simpa [p] using hW_tight v
      have hspan_le : affineSpan ℝ (Set.range p) ≤ affineSpan ℝ F :=
        affineSpan_mono ℝ hp_mem
      have hp_dim :
          Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction = Fintype.card V - 1 := by
        rw [direction_affineSpan]
        exact hW_affine.finrank_vectorSpan <|
          (Nat.sub_add_cancel (Nat.succ_le_of_lt Fintype.card_pos)).symm
      simpa [hp_dim] using
        Submodule.finrank_mono (AffineSubspace.direction_le hspan_le)
    have hdir_le :
        (affineSpan ℝ F).direction ≤ LinearMap.ker (stableSetDotProductLinearMap c) := by
      obtain ⟨v0⟩ := ‹Nonempty V›
      have hx0_eq : c ⬝ᵥ stableSetIndicator (W v0) = 1 := by
        simpa [c, stableSetIndicator_dotProduct] using hW_tight v0
      have hEq :
          F = {x : V → ℝ | x ∈ (stableSetPolytope G) ∧ c ⬝ᵥ x = 1} := by
        ext x
        simp [F, c, stableSetIndicator_dotProduct]
      rw [hEq]
      exact equalitySetDirectionLeKer (P := (stableSetPolytope G)) (c := c)
        (x₀ := stableSetIndicator (W v0)) (δ := 1) hx0_eq
    have hLinear_nonzero : stableSetDotProductLinearMap c ≠ 0 := by
      have hmono :
          ∀ ⦃s t : Set V⦄, G.IsClique t → s ⊆ t → G.IsClique s := by
        intro s t ht hst
        exact ht.subset hst
      have hmax_insert :=
        (Set.maximal_iff_forall_insert (P := G.IsClique) hmono).1 hmax
      have hK_nonempty : K.Nonempty := by
        by_contra hKempty
        have hKeq : K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hKempty
        obtain ⟨v⟩ := ‹Nonempty V›
        have hsingle : G.IsClique (insert v (↑K : Set V)) := by
          simpa [hKeq] using
            (SimpleGraph.isClique_singleton (G := G) v)
        exact hmax_insert.2 v (by simpa [hKeq]) hsingle
      rcases hK_nonempty with ⟨v, hv⟩
      intro hzero
      have hvalue := congrArg (fun L : (V → ℝ) →ₗ[ℝ] ℝ ↦ L (Pi.single v 1)) hzero
      simp [c, stableSetDotProductLinearMap_apply, dotProduct, stableSetIndicator, hv] at hvalue
    have hface_dim_upper :
        Module.finrank ℝ (affineSpan ℝ F).direction ≤ Fintype.card V - 1 := by
      simpa [finrankKerEqCardSubOne (V := V) hLinear_nonzero] using
        Submodule.finrank_mono hdir_le
    have hpoly_dim :
        Module.finrank ℝ (affineSpan ℝ (stableSetPolytope G)).direction = Fintype.card V := by
      rw [affineSpan_stableSetPolytope_eq_top (G := G), AffineSubspace.direction_top,
        finrank_top, Module.finrank_fintype_fun_eq_card]
    rw [isFacetOf_iff]
    refine ⟨hF_nonempty, hF_exposed, ?_⟩
    have hface_dim :
        Module.finrank ℝ (affineSpan ℝ F).direction = Fintype.card V - 1 :=
      le_antisymm hface_dim_upper hface_dim_lower
    calc
      Module.finrank ℝ (affineSpan ℝ F).direction + 1 = Fintype.card V := by
        rw [hface_dim]
        exact Nat.sub_add_cancel (Nat.succ_le_of_lt Fintype.card_pos)
      _ = Module.finrank ℝ (affineSpan ℝ (stableSetPolytope G)).direction := hpoly_dim.symm

end FacetStatements

/-- In a finite nonempty graph, the section of the stable set polytope where the dot product
with a maximal clique's indicator is one is a facet. -/
theorem SimpleGraph.isFacetOf_cliqueIndicator_eq_of_maximal
    [Nonempty V] [Finite V] (K : Finset V) (hK : Maximal G.IsClique K) :
    let _ : Fintype V := Fintype.ofFinite V
    IsFacetOf (stableSetPolytope G)
      {x : V → ℝ | x ∈ stableSetPolytope G ∧ stableSetIndicator K ⬝ᵥ x = 1} := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  change IsFacetOf (stableSetPolytope G)
    {x : V → ℝ | x ∈ stableSetPolytope G ∧ stableSetIndicator K ⬝ᵥ x = 1}
  have hface : SimpleGraph.cliqueFace G K =
      {x : V → ℝ | x ∈ stableSetPolytope G ∧ stableSetIndicator K ⬝ᵥ x = 1} := by
    apply Set.ext
    intro x
    exact (SimpleGraph.mem_cliqueFace_iff G K x).trans (by
      rw [Set.mem_ofPred_eq, stableSetIndicator_dotProduct])
  rw [← hface]
  exact (SimpleGraph.isFacetOf_cliqueFace_iff_maximal G K hK.prop).2 hK

section FacetStatements

variable [Fintype V]

/--
For an odd cycle support `C` contained in `G`, the odd-cycle inequality on
`C.vertexFinset` cuts out a facet of `(stableSetPolytope G)` restricted to `C.vertexFinset` if and only if `C`
is chordless in `G`. -/
theorem SimpleGraph.isFacetOf_oddCycleFace_iff_chordless
    (C : CycleSupport V)
    (hC : C.IsContainedIn G)
    (hodd : Odd C.length) :
    IsFacetOf
      ((stableSetPolytope G) ∩ zero_outside C.vertexFinset)
      (SimpleGraph.oddCycleFace G C) ↔
      C.IsChordlessIn G := by
  classical
  obtain ⟨⟨_ | n, labels⟩, bound⟩ := C
  · change 3 ≤ 0 at bound
    omega
  let C : CycleSupport V := ⟨⟨n + 1, labels⟩, bound⟩
  constructor
  · intro hFacet
    refine ⟨hC, ?_⟩
    intro i j hadj
    by_cases hdOne : Fin.cyclicOffset i j = 1
    · exact Or.inl hdOne
    by_cases heOne : Fin.cyclicOffset j i = 1
    · exact Or.inr heOne
    exfalso
    have hij : i ≠ j := by
      intro hij
      subst j
      have hloop : ¬ G.Adj (C.verts i) (C.verts i) :=
        G.loopless.irrefl (C.verts i)
      exact hloop hadj
    have hzeroThree : 0 < 3 := by decide
    have hlenPos : 0 < C.length := lt_of_lt_of_le hzeroThree C.length_ge_three
    let d := Fin.cyclicOffset i j
    let e := Fin.cyclicOffset j i
    have hdge : 2 ≤ d := by
      have hdneZero : d ≠ 0 := by
        intro hdzero
        exact hij ((cyclicOffset_eq_zero_iff i j).1 hdzero)
      have hdneOne : d ≠ 1 := by
        exact hdOne
      omega
    have hege : 2 ≤ e := by
      have heneZero : e ≠ 0 := by
        intro hezero
        exact hij ((cyclicOffset_eq_zero_iff j i).1 hezero |>.symm)
      have heneOne : e ≠ 1 := by
        exact heOne
      omega
    have hsum : d + e = C.length := by
      exact cyclicOffset_add_reverse i j hij
    change Odd C.length at hodd
    rcases hodd.exists_bit1 with ⟨q, hq⟩
    change C.length = 2 * q + 1 at hq
    rcases Nat.even_or_odd d with hdEven | hdOdd
    · rcases hdEven with ⟨p, hpEq⟩
      have hpPos : 0 < p := by omega
      have hpq : p ≤ q := by omega
      let r := q - p
      have hrPos : 0 < r := by
        dsimp [r]
        omega
      have hlength : C.length = 2 * p + 2 * r + 1 := by
        dsimp [r]
        omega
      have hdEq : d = 2 * p := by omega
      have hendpoint : ((finRotate C.length) ^ (2 * p)) i = j := by
        rw [← hdEq]
        exact finRotate_pow_cyclicOffset i j
      have hchord : G.Adj (C.verts i)
          (C.verts (((finRotate C.length) ^ (2 * p)) i)) := by
        rwa [hendpoint]
      exact (oddCycleFacet_not_of_evenChord (G := G) C hC i p r hpPos hrPos
        hlength hchord) hFacet
    · rcases hdOdd.exists_bit1 with ⟨r, hrEq⟩
      have hrPos : 0 < r := by omega
      have hrq : r ≤ q := by omega
      let p := q - r
      have hpPos : 0 < p := by
        dsimp [p]
        omega
      have hlength : C.length = 2 * p + 2 * r + 1 := by
        dsimp [p]
        omega
      have heEq : e = 2 * p := by
        dsimp [p]
        omega
      have hendpoint : ((finRotate C.length) ^ (2 * p)) j = i := by
        rw [← heEq]
        exact finRotate_pow_cyclicOffset j i
      have hchord : G.Adj (C.verts j)
          (C.verts (((finRotate C.length) ^ (2 * p)) j)) := by
        rw [hendpoint]
        exact hadj.symm
      exact (oddCycleFacet_not_of_evenChord (G := G) C hC j p r hpPos hrPos
        hlength hchord) hFacet
  · intro hChordless
    have hvalid : ∀ ⦃x : V → ℝ⦄, x ∈ (stableSetPolytope G) →
        C.vertexFinset.sum x ≤ odd_cycle_inequality_rhs C := by
      intro x hx
      have hdot : stableSetIndicator C.vertexFinset ⬝ᵥ x ≤
          odd_cycle_inequality_rhs C := by
        apply dotProduct_le_of_mem_stableSetPolytope (G := G) (x := x) _ hx
        intro s hs
        have hsupportEq : C.vertexFinset = C.toCyclicSupport.vertexFinset := rfl
        rw [stableSetIndicator_dotProduct, hsupportEq,
          cyclicSupport_sum_indicator_eq_card, odd_cycle_inequality_rhs_eq]
        exact_mod_cast oddCycleSelectedIndices_card_le (G := G) C hC hodd s hs
      simpa [stableSetIndicator_dotProduct] using hdot
    have hsupportNonempty : C.vertexFinset.Nonempty := by
      have hzeroThree : 0 < 3 := by decide
      have hlenPos : 0 < C.length := lt_of_lt_of_le hzeroThree C.length_ge_three
      let i : Fin C.length := ⟨0, hlenPos⟩
      exact ⟨C.verts i, C.mem_vertexFinset_iff.mpr ⟨i, rfl⟩⟩
    obtain ⟨hfaceNonempty, hlower⟩ :=
      oddCycleFaceSpansSupportedZeroSum (G := G) C hodd hChordless
    -- Alternating tight stable sets provide all supported zero-sum directions, so the generic
    -- supported equality-slice criterion closes the forward implication.
    exact supportedStableSetEquality_isFacetOf (G := G) C.vertexFinset
      (odd_cycle_inequality_rhs C) hsupportNonempty hvalid hfaceNonempty hlower

/-- If an odd antihole support `H` is induced in `G`, then the antihole
inequality cuts out a facet of `(stableSetPolytope G)` restricted to `H.vertexFinset`. -/
theorem SimpleGraph.isFacetOf_antiholeFace
    (H : AntiholeSupport V)
    (hodd : Odd H.length)
    (hInd : H.IsInducedIn G) :
    IsFacetOf
      ((stableSetPolytope G) ∩ zero_outside H.vertexFinset)
      (SimpleGraph.antiholeFace G H) := by
  classical
  have hvalid : ∀ ⦃x : V → ℝ⦄, x ∈ (stableSetPolytope G) → H.vertexFinset.sum x ≤ 2 := by
    intro x hx
    have hdot : stableSetIndicator H.vertexFinset ⬝ᵥ x ≤ 2 := by
      apply dotProduct_le_of_mem_stableSetPolytope (G := G) (x := x) _ hx
      intro s hs
      rw [stableSetIndicator_dotProduct]
      rw [show H.vertexFinset = H.toCyclicSupport.vertexFinset by rfl,
        cyclicSupport_sum_indicator_eq_card]
      exact_mod_cast antiholeSelectedIndices_card_le_two (G := G) H hInd s hs
    simpa [stableSetIndicator_dotProduct] using hdot
  have hsupportNonempty : H.vertexFinset.Nonempty := by
    have hlen_pos : 0 < H.length := lt_of_lt_of_le (by decide) H.length_ge_five
    let i : Fin H.length := ⟨0, hlen_pos⟩
    exact ⟨H.verts i, H.mem_vertexFinset_iff.mpr ⟨i, rfl⟩⟩
  obtain ⟨hfaceNonempty, hlower⟩ :=
    antiholeFaceSpansSupportedZeroSum (G := G) H hodd hInd
  -- Validity, nonemptiness, and the generated zero-sum direction give codimension one.
  exact supportedStableSetEquality_isFacetOf (G := G) H.vertexFinset 2
    hsupportNonempty hvalid hfaceNonempty hlower

end FacetStatements

end

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import ReasLib.LinearAlgebra.AffineSubspace.Direction
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith

/-!
# Polyhedral sets, exposed faces, and facets

A polyhedral set is a finite intersection of closed halfspaces. The module
provides descriptions by inner products, by continuous linear functionals,
and by coordinate inequalities.

The affine dimension of a set is the dimension of the direction of its
affine span. A facet is a nonempty exposed face of relative codimension one.
A valid linear inequality attained at a point exposes its equality set.
Linear and affine equivalences transport exposed faces and facets.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 2.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces* (2017), Chapter 15.
* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 3.18 and 4.12.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Set

/-- A set is polyhedral when finitely many continuous linear inequalities cut it out. -/
def IsPolyhedral {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) : Prop :=
  ∃ n : ℕ, ∃ a : Fin n → E, ∃ b : Fin n → ℝ,
    C = {z | ∀ i, inner ℝ (a i) z ≤ b i}

/-- The finite-halfspace presentation of a polyhedral set. -/
theorem isPolyhedral_iff {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} :
    IsPolyhedral C ↔
      ∃ n : ℕ, ∃ a : Fin n → E, ∃ b : Fin n → ℝ,
        C = {z | ∀ i, inner ℝ (a i) z ≤ b i} := by
  -- Unfolding the predicate exposes exactly the stated halfspace presentation.
  rfl

section RealNormedSpace

variable {H : Type u} [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- A closed half-space is cut out by a continuous real linear functional and a real offset. -/
def closedHalfspace (ℓ : H →L[ℝ] ℝ) (η : ℝ) : Set H :=
  ℓ ⁻¹' Set.Iic η

/-- Membership in a closed half-space means satisfying the defining affine inequality. -/
theorem mem_closedHalfspace_iff {ℓ : H →L[ℝ] ℝ} {η : ℝ} {x : H} :
    x ∈ closedHalfspace ℓ η ↔ ℓ x ≤ η :=
  Iff.rfl

/-- A set is polyhedral by continuous linear functionals when it is the intersection of a
finite family of closed half-spaces defined by those functionals and real offsets. -/
def IsPolyhedralByFunctionals (C : Set H) : Prop :=
  ∃ t : Finset ((H →L[ℝ] ℝ) × ℝ), C = ⋂ p ∈ t, closedHalfspace p.1 p.2

/-- Characterizes polyhedrality by continuous linear functionals as a finite intersection of
their closed half-spaces. -/
theorem isPolyhedralByFunctionals_iff {C : Set H} :
    IsPolyhedralByFunctionals C ↔
      ∃ t : Finset ((H →L[ℝ] ℝ) × ℝ),
        C = ⋂ p ∈ t, closedHalfspace p.1 p.2 :=
  Iff.rfl

end RealNormedSpace

end Set

/-- The affine dimension of a set `P` in a finite-dimensional real vector space is the dimension
of the direction of its affine span. -/
noncomputable def polyhedronDim {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (P : Set E) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ P).direction

/-- In a finite-dimensional real normed space, `F` is a facet of `P` when it is a nonempty
exposed face whose affine dimension is one less than that of `P`. -/
def IsFacetOf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (P F : Set E) : Prop :=
  F.Nonempty ∧
    IsExposed ℝ P F ∧
      Module.finrank ℝ (affineSpan ℝ F).direction + 1 =
        Module.finrank ℝ (affineSpan ℝ P).direction

/-- A facet is characterized by nonemptiness, exposure in the ambient set, and relative affine
codimension one. -/
theorem isFacetOf_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P F : Set E} :
    IsFacetOf P F ↔
      F.Nonempty ∧
        IsExposed ℝ P F ∧
          Module.finrank ℝ (affineSpan ℝ F).direction + 1 =
            Module.finrank ℝ (affineSpan ℝ P).direction := by
  rfl

universe u

/-- A continuous linear equivalence carries an exposed face to an exposed face by
pulling the exposing functional back along the inverse equivalence. -/
theorem isExposed_image_continuousLinearEquiv
    {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F)
    {A B : Set E} (hAB : IsExposed ℝ A B) :
    IsExposed ℝ (e '' A) (e '' B) := by
  intro hB
  rcases hB with ⟨z, hz⟩
  rcases hz with ⟨x, hxB, rfl⟩
  obtain ⟨l, hl⟩ := hAB ⟨x, hxB⟩
  refine ⟨l.comp e.symm.toContinuousLinearMap, ?_⟩
  ext y
  constructor
  · intro hy
    rcases hy with ⟨u, hu, rfl⟩
    rw [hl] at hu
    refine ⟨?_, ?_⟩
    · exact ⟨u, hu.1, rfl⟩
    · intro v hv
      rcases hv with ⟨w, hwA, rfl⟩
      simpa using hu.2 w hwA
  · intro hy
    rcases hy with ⟨hyA, hyMax⟩
    rcases hyA with ⟨u, huA, rfl⟩
    have huB : u ∈ B := by
      rw [hl]
      refine ⟨huA, ?_⟩
      intro w hwA
      have hwImage : e w ∈ e '' A := ⟨w, hwA, rfl⟩
      simpa using hyMax (e w) hwImage
    exact ⟨u, huB, rfl⟩

/-- Under a continuous linear equivalence `e` between finite-dimensional real normed spaces,
`B` is a facet of `A` exactly when `e '' B` is a facet of `e '' A`. -/
theorem isFacetOf_image_continuousLinearEquiv
    {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃L[ℝ] F)
    {A B : Set E} :
    IsFacetOf A B ↔ IsFacetOf (e '' A) (e '' B) := by
  constructor
  · intro hB
    rcases isFacetOf_iff.mp hB with ⟨hB_nonempty, hB_exposed, hB_codim⟩
    have hcodim_image :
        Module.finrank ℝ (affineSpan ℝ (e '' B)).direction + 1 =
          Module.finrank ℝ (affineSpan ℝ (e '' A)).direction := by
      rw [finrank_direction_affineSpan_image_continuousLinearEquiv e B,
        finrank_direction_affineSpan_image_continuousLinearEquiv e A]
      exact hB_codim
    refine (isFacetOf_iff).2 ⟨?_, ?_, hcodim_image⟩
    · rcases hB_nonempty with ⟨x, hx⟩
      exact ⟨e x, ⟨x, hx, rfl⟩⟩
    · exact isExposed_image_continuousLinearEquiv e hB_exposed
  · intro hB
    rcases isFacetOf_iff.mp hB with ⟨hB_nonempty, hB_exposed, hB_codim⟩
    have hsymm_image_A : e.symm '' (e '' A) = A := by
      simp
    have hsymm_image_B : e.symm '' (e '' B) = B := by
      simp
    have hB_exposed_preimage :
        IsExposed ℝ (e.symm '' (e '' A)) (e.symm '' (e '' B)) := by
      simpa using isExposed_image_continuousLinearEquiv e.symm hB_exposed
    have hcodim_preimage :
        Module.finrank ℝ (affineSpan ℝ (e.symm '' (e '' B))).direction + 1 =
          Module.finrank ℝ (affineSpan ℝ (e.symm '' (e '' A))).direction := by
      rw [finrank_direction_affineSpan_image_continuousLinearEquiv e.symm (e '' B),
        finrank_direction_affineSpan_image_continuousLinearEquiv e.symm (e '' A)]
      exact hB_codim
    refine (isFacetOf_iff).2 ?_
    refine ⟨?_, ?_, ?_⟩
    · rcases hB_nonempty with ⟨y, hy⟩
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨x, hx⟩
    · simpa [hsymm_image_A, hsymm_image_B] using hB_exposed_preimage
    · rw [hsymm_image_B, hsymm_image_A] at hcodim_preimage
      exact hcodim_preimage

/-- Exposed faces transport through affine equivalences of
finite-dimensional real spaces. -/
lemma isExposed_image_affineEquiv
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃ᵃ[ℝ] F)
    {A B : Set E}
    (hAB : IsExposed ℝ A B) :
    IsExposed ℝ (e '' A) (e '' B) := by
  intro hB
  rcases hB with ⟨z, x, hxB, rfl⟩
  obtain ⟨l, hl⟩ := hAB ⟨x, hxB⟩
  let L : StrongDual ℝ F :=
    l.comp e.linear.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hcompare (u v : E) : L (e u) ≤ L (e v) ↔ l u ≤ l v := by
    -- Affine translations cancel when the two functional values are compared.
    have hdiff : L (e u) - L (e v) = l u - l v := by
      calc
        L (e u) - L (e v) = L (e u - e v) := by rw [map_sub]
        _ = l (e.linear.symm (e u - e v)) := rfl
        _ = l (u - v) := by
          have hediff : e u - e v = e.linear (u - v) := by
            symm
            exact e.toAffineMap.linear_apply_vsub u v
          rw [hediff]
          simp
        _ = l u - l v := by rw [map_sub]
    constructor <;> intro h <;> linarith
  refine ⟨L, ?_⟩
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [hl] at hu
    refine ⟨⟨u, hu.1, rfl⟩, ?_⟩
    rintro _ ⟨v, hvA, rfl⟩
    exact (hcompare v u).2 (hu.2 v hvA)
  · rintro ⟨⟨u, huA, huy⟩, hymax⟩
    subst y
    refine ⟨u, ?_, rfl⟩
    rw [hl]
    refine ⟨huA, ?_⟩
    intro v hvA
    exact (hcompare v u).1 (hymax (e v) ⟨v, hvA, rfl⟩)

/-- Affine equivalences preserve affine-span direction dimension. -/
private lemma finrank_affineSpan_image_affineEquiv
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃ᵃ[ℝ] F)
    (S : Set E) :
    Module.finrank ℝ (affineSpan ℝ (e '' S)).direction =
      Module.finrank ℝ (affineSpan ℝ S).direction := by
  have hmap : affineSpan ℝ (e '' S) = (affineSpan ℝ S).map e.toAffineMap := by
    -- Push the affine span through the same equivalence used on the set.
    symm
    exact AffineSubspace.map_span e.toAffineMap S
  rw [hmap, AffineSubspace.map_direction]
  exact LinearEquiv.finrank_map_eq e.linear (affineSpan ℝ S).direction

/-- A facet transports forward through an affine equivalence. -/
private lemma isFacetOf_image_affineEquiv_forward
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃ᵃ[ℝ] F)
    {A B : Set E}
    (h : IsFacetOf A B) :
    IsFacetOf (e '' A) (e '' B) := by
  rcases h with ⟨hB, hE, hdim⟩
  refine ⟨hB.image e, isExposed_image_affineEquiv e hE, ?_⟩
  rw [finrank_affineSpan_image_affineEquiv e B,
    finrank_affineSpan_image_affineEquiv e A]
  exact hdim

/-- Facets transport in both directions through an affine equivalence. -/
lemma isFacetOf_image_affineEquiv
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃ᵃ[ℝ] F)
    {A B : Set E} :
    IsFacetOf A B ↔ IsFacetOf (e '' A) (e '' B) := by
  refine ⟨isFacetOf_image_affineEquiv_forward e, ?_⟩
  intro h
  have h' := isFacetOf_image_affineEquiv_forward e.symm h
  have hA : e.symm '' (e '' A) = A := by
    ext x
    simp
  have hB : e.symm '' (e '' B) = B := by
    ext x
    simp
  rw [hA, hB] at h'
  exact h'

/-- Affine equivalences inject the facet family into the facets of the
image. -/
lemma facetCount_le_affineImage
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃ᵃ[ℝ] F)
    (A : Set E) :
    {B : Set E | IsFacetOf A B}.encard ≤
      {C : Set F | IsFacetOf (e '' A) C}.encard := by
  let mapFace : Set E → Set F := fun B ↦ e '' B
  have hmapFace_injective : Function.Injective mapFace := by
    intro B C hBC
    dsimp [mapFace] at hBC
    ext x
    constructor
    · intro hx
      have hex : e x ∈ e '' B := ⟨x, hx, rfl⟩
      rw [hBC] at hex
      simpa using hex
    · intro hx
      have hex : e x ∈ e '' C := ⟨x, hx, rfl⟩
      rw [← hBC] at hex
      simpa using hex
  have himage_subset :
      mapFace '' {B : Set E | IsFacetOf A B} ⊆
        {C : Set F | IsFacetOf (e '' A) C} := by
    rintro C ⟨B, hB, rfl⟩
    exact (isFacetOf_image_affineEquiv e).1 hB
  -- Count the injective image and then enlarge to the full image-facet family.
  calc
    {B : Set E | IsFacetOf A B}.encard =
        (mapFace '' {B : Set E | IsFacetOf A B}).encard := by
          exact (hmapFace_injective.injOn.encard_image).symm
    _ ≤ {C : Set F | IsFacetOf (e '' A) C}.encard := Set.encard_mono himage_subset

namespace LinearMap

/-- If a valid linear inequality is tight at one point, its equality
set coincides with the exposed set cut out by the corresponding continuous linear functional. -/
theorem eq_set_eq_toExposed_of_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} {L : E →ₗ[ℝ] ℝ} {δ : ℝ} {x₀ : E}
    (hvalid : ∀ ⦃x : E⦄, x ∈ P → L x ≤ δ)
    (hx₀ : x₀ ∈ P) (hx₀_eq : L x₀ = δ) :
    {x : E | x ∈ P ∧ L x = δ} =
      (⟨L, L.continuous_of_finiteDimensional⟩ : E →L[ℝ] ℝ).toExposed P := by
  -- Tightness at one point identifies the exposed set with the equality set.
  ext x
  constructor
  · rintro ⟨hxP, hxEq⟩
    refine ⟨hxP, fun y hyP ↦ ?_⟩
    calc
      L y ≤ δ := hvalid hyP
      _ = L x := hxEq.symm
  · intro hx
    refine ⟨hx.1, ?_⟩
    have hx₀_le : L x₀ ≤ L x := hx.2 x₀ hx₀
    have hx_le : L x ≤ L x₀ := by
      simpa [hx₀_eq] using hvalid hx.1
    exact (le_antisymm hx_le hx₀_le).trans hx₀_eq

end LinearMap

/-- A set is a polyhedral convex set if it can be expressed as the
intersection of finitely many closed half-spaces in `Real^n`. -/
def IsPolyhedralConvexSet (n : Nat) (C : Set (Fin n → Real)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : ι → Fin n → Real) (β : ι → Real),
    C = ⋂ i, {x : Fin n → ℝ | x ⬝ᵥ b i ≤ β i}

/-- A coordinate set is an intersection of finitely many dot-product half-spaces exactly
when its image in Euclidean space is polyhedral. -/
theorem isPolyhedralConvexSet_iff_isPolyhedral_image (n : Nat) (C : Set (Fin n → ℝ)) :
    IsPolyhedralConvexSet n C ↔ Set.IsPolyhedral (WithLp.toLp 2 '' C) := by
  classical
  constructor
  · rintro ⟨ι, _, b, β, rfl⟩
    let e := Fintype.equivFin ι
    refine ⟨Fintype.card ι, fun j => WithLp.toLp 2 (b (e.symm j)), β ∘ e.symm, ?_⟩
    ext z
    obtain ⟨x, rfl⟩ := WithLp.toLp_surjective 2 z
    rw [(WithLp.toLp_injective 2).mem_set_image]
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, EuclideanSpace.inner_toLp_toLp,
      star_trivial, Function.comp_apply]
    exact e.symm.surjective.forall (p := fun i => x ⬝ᵥ b i ≤ β i)
  · rintro ⟨k, b, β, hC⟩
    refine ⟨Fin k, inferInstance, WithLp.ofLp ∘ b, β, ?_⟩
    ext x
    have hx := Set.ext_iff.mp hC (WithLp.toLp 2 x)
    rw [(WithLp.toLp_injective 2).mem_set_image] at hx
    have hinner (i : Fin k) :
        inner ℝ (b i) (WithLp.toLp 2 x) = x ⬝ᵥ WithLp.ofLp (b i) := by
      simpa only [WithLp.toLp_ofLp, star_trivial] using
        (EuclideanSpace.inner_toLp_toLp (WithLp.ofLp (b i)) x)
    simpa only [Set.mem_iInter, Set.mem_ofPred_eq, Function.comp_apply, hinner] using hx

/-- If `D` lies in an affine subspace `A`, then the dimension of `D` is at most the finrank of
`A.direction`. -/
lemma polyhedronDim_le_finrank_direction_of_subset_affineSubspace {E : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} {A : AffineSubspace ℝ E}
    (hDA : D ⊆ (A : Set E)) :
    polyhedronDim D ≤ Module.finrank Real A.direction := by
  have hspan : affineSpan Real D ≤ A := affineSpan_le_of_subset_coe (k := Real) hDA
  have hdir : (affineSpan Real D).direction ≤ A.direction := AffineSubspace.direction_le hspan
  simpa [polyhedronDim] using (Submodule.finrank_mono hdir)

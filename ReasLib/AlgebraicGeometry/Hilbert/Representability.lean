/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Hilbert.Functor
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import ReasLib.AlgebraicGeometry.Scheme.Limit.Preservation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.CategoryTheory.RepresentablePresheaf
public import Mathlib.AlgebraicGeometry.Fiber
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Module.BaseChange.Map
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Immersion
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.LocalCokernel
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion.Pushforward
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample
public import Mathlib.AlgebraicGeometry.Sites.Representability
public import ReasLib.AlgebraicGeometry.Scheme.BigZariski.Subfunctor
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Affine.Over
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiAffine.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Basic
public import ReasLib.CategoryTheory.Monoidal.InvertibleQuotient.IsoClass
public import ReasLib.CategoryTheory.Limits.Shapes.Pullback.Graph
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower.DegreeOne
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SymmetricPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Commutative
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower.Multiplication
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Lift
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.DegreeOneQuotient
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic

/-!
# Affine neighborhoods of finite families in fibers

For the study of Hilbert functor representability, `FiberPointsContainedInAffineOpen`
expresses that every family of a fixed finite size in a single fiber of `X ⟶ S`
is contained in a common affine open of `X`. The condition holds when `X` is affine
or quasi-affine. The quasi-affine case uses prime avoidance to find a principal open
around the family inside the image of `X` in the spectrum of its global sections.
The condition also holds for a quasi-affine morphism by working over affine opens
of the base.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Hilbert

/-- A finite family of points in one fiber of `X ⟶ S` is contained in an affine open of `X`. -/
class FiberPointsContainedInAffineOpen {S : Scheme.{u}} (X : Over S) (d : ℕ) : Prop where
  exists_affineOpen (s : S) (x : Fin d → X.left)
    (hx : ∀ i, X.hom.base (x i) = s) :
      ∃ U : X.left.affineOpens, ∀ i, x i ∈ (U : X.left.Opens)

/-- An affine scheme contains every finite family of its points in an affine open. -/
instance fiberPointsContainedInAffineOpen_of_isAffine {S : Scheme.{u}} (X : Over S) (d : ℕ)
    [IsAffine X.left] : FiberPointsContainedInAffineOpen X d where
  exists_affineOpen _ _ _ := ⟨⟨⊤, isAffineOpen_top X.left⟩, fun _ ↦ trivial⟩

/-- Prime avoidance gives a basic open around a finite family inside any open of a spectrum. -/
private theorem exists_basicOpen_containing_family
    {R : Type u} [CommRing R] {d : ℕ}
    (p : Fin d → PrimeSpectrum R) (U : TopologicalSpace.Opens (PrimeSpectrum R))
    (hp : ∀ i, p i ∈ U) :
    ∃ r : R, (∀ i, p i ∈ PrimeSpectrum.basicOpen r) ∧ PrimeSpectrum.basicOpen r ≤ U := by
  classical
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp U.isOpen.isClosed_compl
  have hnot : ¬(I : Set R) ⊆ ⋃ q ∈ Set.range (fun i ↦ (p i).asIdeal), (q : Set R) := by
    intro h
    have hprime : ∀ q ∈ Set.range (fun i ↦ (p i).asIdeal), q ≠ ⊤ → q ≠ ⊤ → q.IsPrime := by
      rintro q ⟨i, rfl⟩ _ _
      exact (p i).isPrime
    obtain ⟨q, ⟨i, rfl⟩, hq⟩ :=
      (Ideal.subset_union_prime_finite (Set.finite_range _) (f := id) ⊤ ⊤ hprime).mp h
    have hpi : p i ∈ (U : Set (PrimeSpectrum R))ᶜ := by
      rw [hI]
      exact hq
    exact hpi (hp i)
  obtain ⟨r, hrI, hr⟩ := Set.not_subset.mp hnot
  refine ⟨r, ?_, ?_⟩
  · intro i
    change r ∉ (p i).asIdeal
    intro hri
    exact hr (Set.mem_biUnion (Set.mem_range_self i) hri)
  · intro q hq
    by_contra hqU
    have hqI : I ≤ q.asIdeal := by
      apply (PrimeSpectrum.mem_zeroLocus q I).mp
      rw [← hI]
      exact hqU
    exact hq (hqI hrI)

/-- A quasi-affine scheme contains every finite family of points in an affine open. -/
@[instance]
theorem fiberPointsContainedInAffineOpen_of_isQuasiAffine
    {S : Scheme.{u}} (X : Over S) (d : ℕ) [X.left.IsQuasiAffine] :
    FiberPointsContainedInAffineOpen X d where
  exists_affineOpen _ x _ := by
    obtain ⟨r, hr, hU⟩ := exists_basicOpen_containing_family
      (fun i ↦ X.left.toSpecΓ (x i)) X.left.toSpecΓ.opensRange (fun i ↦ ⟨x i, rfl⟩)
    exact ⟨⟨X.left.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen r,
      (IsAffineOpen.Spec_basicOpen r).preimage_of_isOpenImmersion X.left.toSpecΓ hU⟩, hr⟩

/-- Affine neighborhoods of a fiber can be found after restricting to a neighborhood of its
base point, then mapped back along the open immersion. -/
private theorem fiberPointsContainedInAffineOpen_of_baseOpen
    {S : Scheme.{u}} (X : Over S) (d : ℕ)
    (h : ∀ s : S, ∃ U : S.Opens, s ∈ U ∧
      FiberPointsContainedInAffineOpen (Over.mk (X.hom ∣_ U)) d) :
    FiberPointsContainedInAffineOpen X d where
  exists_affineOpen s x hx := by
    obtain ⟨U, hsU, hU⟩ := h s
    let y : Fin d → (X.hom ⁻¹ᵁ U).toScheme := fun i ↦
      ⟨x i, by
        change X.hom.base (x i) ∈ U
        rw [hx i]
        exact hsU⟩
    have hy : ∀ i, (X.hom ∣_ U).base (y i) = ⟨s, hsU⟩ := by
      intro i
      apply Subtype.ext
      simpa only [morphismRestrict_base_coe] using hx i
    obtain ⟨V, hV⟩ : ∃ V : (X.hom ⁻¹ᵁ U).toScheme.affineOpens,
        ∀ i, y i ∈ V.1 := hU.exists_affineOpen ⟨s, hsU⟩ y hy
    refine ⟨⟨(X.hom ⁻¹ᵁ U).ι ''ᵁ V.1,
      V.2.image_of_isOpenImmersion (X.hom ⁻¹ᵁ U).ι⟩, ?_⟩
    intro i
    exact ⟨y i, hV i, rfl⟩

/-- A quasi-affine morphism has an affine open containing every finite family of points
in one fiber. -/
theorem fiberPointsContainedInAffineOpen_of_quasiAffineHom
    {S : Scheme.{u}} (X : Over S) (d : ℕ) (hf : QuasiAffineHom X.hom) :
    FiberPointsContainedInAffineOpen X d := by
  apply fiberPointsContainedInAffineOpen_of_baseOpen X d
  intro s
  obtain ⟨U, hU, hsU, _⟩ := exists_isAffineOpen_mem_and_subset
    (show s ∈ (⊤ : S.Opens) from trivial)
  haveI : (Over.mk (X.hom ∣_ U)).left.IsQuasiAffine := hf ⟨U, hU⟩
  exact ⟨U, hsU, fiberPointsContainedInAffineOpen_of_isQuasiAffine
    (Over.mk (X.hom ∣_ U)) d⟩

end AlgebraicGeometry.Hilbert

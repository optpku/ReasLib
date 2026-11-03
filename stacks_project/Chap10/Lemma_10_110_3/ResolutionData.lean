/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Ideal.Cotangent
public import ReasLib.Algebra.Homology.ChainComplex.FreeResolution.Bounded.LocalRing
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits IsLocalRing

section

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

local notation "moduleSingle[" R "]" M =>
  CategoryTheory.Functor.obj (ChainComplex.single₀ (ModuleCat R)) (ModuleCat.of R M)

omit [IsNoetherianRing R] in
/-- Helper for Lemma 10.110.3: the residue-field module is nonzero in `ModuleCat R`. -/
lemma residueField_module_not_isZero :
    ¬ Limits.IsZero (ModuleCat.of R (ResidueField R)) := by
  -- A field is nontrivial, so its image in `ModuleCat` cannot be a zero object.
  intro hzero
  have hsub :
      Subsingleton (ResidueField R) :=
    (ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of R (ResidueField R))).1 hzero
  have hnontrivial : Nontrivial (ResidueField R) := inferInstance
  exact (not_subsingleton_iff_nontrivial.mpr hnontrivial) hsub

/-- Helper for Lemma 10.110.3: once the cotangent space has dimension `d + 1`, we can choose a
`Fin (d + 1)`-indexed basis and lift it to generators of the maximal ideal. -/
lemma cotangent_basis_lift_generates_maximalIdeal
    {d : ℕ}
    (hfinrank : Module.finrank (ResidueField R) (CotangentSpace R) = d + 1) :
    ∃ b : Module.Basis (Fin (d + 1)) (ResidueField R) (CotangentSpace R),
      ∃ x : Fin (d + 1) → maximalIdeal R,
        (∀ i, (maximalIdeal R).toCotangent (x i) = b i) ∧
          Submodule.span R (Set.range x) = ⊤ := by
  let _ : Module.Finite (ResidueField R) (CotangentSpace R) :=
    Module.finite_of_finrank_eq_succ hfinrank
  let b : Module.Basis (Fin (d + 1)) (ResidueField R) (CotangentSpace R) :=
    Module.finBasisOfFinrankEq (ResidueField R) (CotangentSpace R) hfinrank
  choose x hx using fun i : Fin (d + 1) ↦ (maximalIdeal R).toCotangent_surjective (b i)
  have himage :
      (maximalIdeal R).toCotangent '' Set.range x =
        Set.range fun i : Fin (d + 1) ↦ (maximalIdeal R).toCotangent (x i) := by
    ext y
    constructor
    · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨x i, ⟨i, rfl⟩, rfl⟩
  have hspan_image :
      Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' Set.range x) = ⊤ := by
    -- The chosen lifts hit each basis vector, so their images already span the cotangent space.
    rw [himage]
    simpa [hx] using b.span_eq
  have hspan :
      Submodule.span R (Set.range x) = ⊤ := by
    -- In a Noetherian local ring, generating the cotangent space is equivalent to generating `𝔪`.
    exact
      (CotangentSpace.span_image_eq_top_iff (R := R) (s := Set.range x)).1 hspan_image
  exact ⟨b, x, hx, hspan⟩

/-- Helper for Lemma 10.110.3: the top exterior power of a `(d + 1)`-dimensional cotangent space
is nontrivial. -/
lemma top_exterior_cotangentSpace_nontrivial
    {d : ℕ}
    (hfinrank : Module.finrank (ResidueField R) (CotangentSpace R) = d + 1) :
    Nontrivial (⋀[ResidueField R]^(d + 1) (CotangentSpace R)) := by
  let _ : Module.Finite (ResidueField R) (CotangentSpace R) :=
    Module.finite_of_finrank_eq_succ hfinrank
  let _ : Module.Free (ResidueField R) (CotangentSpace R) := inferInstance
  let _ : Module.Free (ResidueField R) (⋀[ResidueField R]^(d + 1) (CotangentSpace R)) :=
    inferInstance
  let _ : Module.Finite (ResidueField R) (⋀[ResidueField R]^(d + 1) (CotangentSpace R)) :=
    inferInstance
  have htop :
      Module.finrank (ResidueField R) (⋀[ResidueField R]^(d + 1) (CotangentSpace R)) = 1 := by
    -- The top exterior power has basis indexed by the singleton subsets of the chosen basis.
    rw [exteriorPower.finrank_eq]
    simp [hfinrank]
  exact Module.nontrivial_of_finrank_eq_succ (R := ResidueField R) htop

omit [CommRing R] [IsLocalRing R] [IsNoetherianRing R] in
/-- Helper for Chap10 Lemma 10 110 3: the top exterior power of standard `n`-space over a field
is nontrivial. -/
lemma topExteriorFinFun_nontrivial (k : Type u) [Field k] (n : ℕ) :
    Nontrivial (⋀[k]^n (Fin n → k)) := by
  -- The exterior-power finrank formula gives dimension one in top degree.
  let _ : Module.Free k (⋀[k]^n (Fin n → k)) := inferInstance
  let _ : Module.Finite k (⋀[k]^n (Fin n → k)) := inferInstance
  have htop : Module.finrank k (⋀[k]^n (Fin n → k)) = 1 := by
    rw [exteriorPower.finrank_eq]
    simp
  exact Module.nontrivial_of_finrank_eq_succ (R := k) htop

end

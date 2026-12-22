/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Rees.Blowup
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Affine
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafificationCoefficients
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation

/-!
# Rees projective spectra on affine étale charts

Restricted section ideals determine Rees projective schemes with their canonical
structure morphisms and affine homogeneous-localization chart coverings.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Blowup

/-- Degree-one Rees monomials generate the Rees algebra over its coefficient ring. -/
private theorem reesDegreeOne_adjoin_top {R : Type u} [CommRing R] (I : Ideal R) :
    Algebra.adjoin R (Set.range (ReesAlgebra.Grading.degreeOne I)) = ⊤ := by
  apply Subalgebra.map_injective (f := (reesAlgebra I).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val]
  convert adjoin_monomial_eq_reesAlgebra I using 2
  ext p
  constructor
  · rintro ⟨x, ⟨a, rfl⟩, rfl⟩
    exact ⟨a.1, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ReesAlgebra.Grading.degreeOne I ⟨a, ha⟩, ⟨_, rfl⟩, rfl⟩

/-- A covering family induces a locally surjective coproduct of representable presheaves. -/
private theorem yonedaSigma_locallySurjective {C : Type*} [Category C]
    (J : GrothendieckTopology C) {ι : Type u} {T : C} {Ti : ι → C}
    (f : ∀ i, Ti i ⟶ T) (hf : Sieve.ofArrows Ti f ∈ J T) :
    Presheaf.IsLocallySurjective J (Sigma.desc (fun i ↦ yoneda.map (f i))) := by
  constructor
  intro V q
  apply J.superset_covering _ (J.pullback_stable q hf)
  rintro W g ⟨Z, p, r, ⟨i⟩, h⟩
  refine ⟨(Sigma.ι (fun i ↦ yoneda.obj (Ti i)) i).app (op W) p, ?_⟩
  have hfac := NatTrans.congr_app (Sigma.ι_desc (fun i ↦ yoneda.map (f i)) i) (op W)
  exact (ConcreteCategory.congr_hom hfac p).trans h

end AlgebraicGeometry.AlgebraicSpace.Blowup

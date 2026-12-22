/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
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
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Reduced.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsScheme

/-!
# Étale base change of conormal sheaves

Canonical comparison and naturality of the conormal sheaf of an immersion along
étale scheme charts, with the induced maps between coborder opens.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Conormal

variable {S : Scheme.{u}} {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsImmersion i]
variable {U : Over S} (φ : ofOver U ⟶ X) [Etale φ]

/-- The fibre product `Z_U = U ×_X Z`, realised as `pullback i φ`. -/
noncomputable abbrev space : AlgebraicSpace S :=
  pullback i φ

/-- The projection `Z_U ⟶ U`, a locally closed immersion. -/
noncomputable abbrev ι : space i φ ⟶ ofOver U :=
  pullback.snd i φ

/-- The projection `Z_U ⟶ Z` along which `C_{Z/X}` is restricted to `Z_U`. -/
noncomputable abbrev toZ : space i φ ⟶ Z :=
  pullback.fst i φ

/-- The morphism `Z_U ⟶ Z_V` induced by a morphism of étale charts. -/
noncomputable def spaceMap {V : Over S} (ψ : ofOver V ⟶ X) [Etale ψ] (f : ofOver U ⟶ ofOver V)
    (hf : f ≫ ψ = φ) : space i φ ⟶ space i ψ :=
  pullback.map i φ i ψ (𝟙 Z) f (𝟙 X)
    ((Category.comp_id i).trans (Category.id_comp i).symm)
    ((Category.comp_id φ).trans hf.symm)

end AlgebraicGeometry.AlgebraicSpace.Hom.Conormal

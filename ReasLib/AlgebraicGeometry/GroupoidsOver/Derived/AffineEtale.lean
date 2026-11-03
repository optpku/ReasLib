/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.CommRing
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Affine
public import ReasLib.CategoryTheory.Adjunction.Restriction.InverseImage
public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.Closure
public import ReasLib.CategoryTheory.Fibered.InheritedTopology
public import ReasLib.CategoryTheory.Sites.MorphismOfSites.Topology
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Derived.QuasiCoherent
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.TensorSections
public import ReasLib.Algebra.Homology.CochainComplex.KFlat

/-!
# Affine étale comparison of the chaotic affine site

The identity-on-objects morphism of ringed sites
`ε : 𝒳_affine,étale ⟶ 𝒳_affine` from the inherited affine étale topology to
the chaotic topology on `𝒳_affine`, together with the derived adjunction
`ε^* ⊣ Rε_*`, its K-flat slice-sections comparison, and the resulting
equivalences on quasi-coherent derived objects.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty
open CategoryTheory.ModulesOnCategory
open RingedSite RingedSite.Hom

noncomputable section

universe u w

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} (X : GroupoidsOver S)

variable [∀ P : (affineSite X)ᵒᵖ ⥤ CommRingCat.{u + 1},
    (𝟭 (affineSite X)).op.HasLeftKanExtension P]

end AlgebraicGeometry.GroupoidsOver

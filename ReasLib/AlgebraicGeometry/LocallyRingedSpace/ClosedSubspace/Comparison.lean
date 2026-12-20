/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.ClosedSubspace.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.SupportedQuotient
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.IdealSubobject.Pullback
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison of associated closed subspaces

This leaf compares any realization of an associated closed subspace with the canonical ideal
quotient. The forward map is explicit quotient-eliminator data. Invertibility and uniqueness are
exposed as propositions; no inverse is extracted from a deferred `IsIso` proof.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace

variable {X Y Z : LocallyRingedSpace.{u}}
variable {I : IdealSubobject Y} {f : X ⟶ Y} {i : Z ⟶ Y}

/-- Comparison morphisms over the ambient space into an associated closed subspace are equal. -/
@[stacks 01HO "extensionality for associated closed subspaces"]
theorem ClosedSubspace.IsAssociated.hom_ext
    (hi : ClosedSubspace.IsAssociated i I)
    {g g' : X ⟶ Z} (hg : g ≫ i = f) (hg' : g' ≫ i = f) :
    g = g' := by
  have hclosed := hi.toIsClosedImmersion.isClosedEmbedding
  haveI : Mono i.toShHom :=
    SheafedSpace.mono_of_base_injective_of_stalk_epi i.toShHom hclosed.injective
      fun z => by
        have hpush : IsIso (Z.presheaf.stalkPushforward CommRingCat i.base z) :=
          TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing CommRingCat
            hclosed.isInducing Z.presheaf z
        have hsurj :=
          (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks i.toHom.c).mp
            hi.toIsClosedImmersion.toIsLocallySurjective
            (i.base z)
        change Epi ((TopCat.Presheaf.stalkFunctor CommRingCat (i.base z)).map i.toHom.c ≫
          Z.presheaf.stalkPushforward CommRingCat i.base z)
        exact epi_comp' (ConcreteCategory.epi_of_surjective _ hsurj)
          (@IsIso.epi_of_iso _ _ _ _ _ hpush)
  haveI : Mono i := forgetToSheafedSpace.mono_of_mono_map
    (inferInstance : Mono i.toShHom)
  exact (cancel_mono i).mp (hg.trans hg'.symm)

/-- Morphisms in the slice category into an associated closed subspace form a subsingleton. -/
@[stacks 01HO "slice morphisms into an associated closed subspace"]
theorem ClosedSubspace.IsAssociated.overHom_subsingleton
    (hi : ClosedSubspace.IsAssociated i I) (f : X ⟶ Y) :
    Subsingleton (Over.mk f ⟶ Over.mk i) := by
  refine ⟨fun g g' => ?_⟩
  apply Over.OverMorphism.ext
  exact hi.hom_ext (Over.w g) (Over.w g')

/-- Isomorphisms in the slice category into an associated closed subspace form a subsingleton. -/
@[stacks 01HO "slice isomorphisms into an associated closed subspace"]
theorem ClosedSubspace.IsAssociated.overIso_subsingleton
    (hi : ClosedSubspace.IsAssociated i I) (f : X ⟶ Y) :
    Subsingleton (Over.mk f ≅ Over.mk i) := by
  letI := hi.overHom_subsingleton f
  exact ⟨fun e e' => Iso.ext (Subsingleton.elim e.hom e'.hom)⟩

end AlgebraicGeometry.LocallyRingedSpace

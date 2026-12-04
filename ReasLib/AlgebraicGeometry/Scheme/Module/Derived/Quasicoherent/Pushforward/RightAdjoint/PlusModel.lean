/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Adjunction.BaseChange.Isomorphism
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.ToUnbounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Composition.Plus
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.LeftDerived
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.RightAdjoint
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.RightAdjoint.Support
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RightAdjoint.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RightAdjoint.Composition

/-!
# Detecting functor isomorphisms in the bounded-below category

For two functors between bounded-below derived categories with quasi-coherent
cohomology, `Plus.isoOfAmbientIso` lifts a natural isomorphism between their
composites with the inclusion into the ambient unbounded derived category.
The construction uses full faithfulness of that inclusion.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

namespace OpenImmersion

end OpenImmersion

/-- Lift an isomorphism detected after forgetting bounded-below quasicoherent objects to
the bounded-below category. -/
noncomputable def Plus.isoOfAmbientIso {X Y : Scheme.{u}}
    (F G : Plus X ⥤ Plus Y)
    (e : F ⋙ DerivedCategory.Plus.CohomologyIn.ambient
          (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace) ≅
        G ⋙ DerivedCategory.Plus.CohomologyIn.ambient
          (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)) : F ≅ G :=
  (((ObjectProperty.fullyFaithfulι
      (DerivedCategory.Plus.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace))).comp
      DerivedCategory.TStructure.t.plus.fullyFaithfulι).whiskeringRight
        (Plus X)).preimageIso e

end AlgebraicGeometry.Scheme.DerivedQCoh

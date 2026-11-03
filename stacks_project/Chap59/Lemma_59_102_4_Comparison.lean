/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ph.EtaleComparison

/-!
# Interfaces for the ph/étale comparison

Typed checks expose the proper morphism property, torsion inverse-image coefficients,
and comparison situation through the shared mathematical owner.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.GrothendieckTopology
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale.SmallToBig
open CategoryTheory.Sheaf
open AlgebraicGeometry.Scheme.PhComparison

universe u i

/- Proper morphisms in the slice category `Over S`. -/
#check (AlgebraicGeometry.Scheme.PhComparison.properOver :
    ∀ (S : Scheme.{u}),
    MorphismProperty (Over S))

/- A morphism in `Over S` is proper iff its underlying scheme morphism is proper. -/

/- Proper morphisms in `Over S` admit pullbacks. -/
#check (AlgebraicGeometry.Scheme.PhComparison.properOver_hasPullbacks :
    ∀ (S : Scheme.{u}),
    (properOver S).HasPullbacks)

/- Proper morphisms in `Over S` are stable under base change. -/

/- The big étale topology on `Over S` is coarser than the big ph topology. -/

/- Abelian-group-valued sheafification exists on every iterated étale slice at the
topology-comparison coefficient universe. -/

/- Abelian sheaves on iterated étale slices have injective resolutions at the
topology-comparison coefficient universe. -/

/- Direct image of abelian sheaves along postcomposition on iterated étale slices
is additive. -/

/- The site functor `π_X` from the small étale site of `X` to the iterated étale
slice `(Sch/S)_étale / X`. -/
#check (AlgebraicGeometry.Scheme.PhComparison.piSiteFunctor :
    ∀ {S : Scheme.{u}} (X : Over S),
    X.left.Etale ⥤ Over X)

/- Forgetting the slice over `X` recovers étale relocalization into `Over S`. -/

/- The site functor `π_X` is continuous from the small étale topology to the étale
topology on the iterated slice. -/

/- Étale relocalization into an iterated slice admits left Kan extensions on
abelian presheaves at the topology-comparison coefficient universe. -/

/- Inverse image `π_X⁻¹` on abelian sheaves, landing in the étale iterated slice. -/

/- Inverse image `π_X⁻¹` is the sheaf pullback along `piSiteFunctor X`. -/

/- The coefficient family `A'_X` of sheaves on `(Sch/X)_étale` of the form `π_X⁻¹ F`
for a torsion abelian sheaf `F` on `X_étale`. -/

/- Membership in `A'_X` means being isomorphic to `π_X⁻¹ F` for some torsion abelian
sheaf on the small étale site. -/

/- The inverse image of a torsion small-étale sheaf lies in `A'_X`. -/

/- Each coefficient family `A'_X` is a weak Serre subcategory. -/

/- Inverse image along a morphism of the slice preserves the torsion `π⁻¹`
coefficient family. -/

/- A torsion `π⁻¹` coefficient sheaf on the étale slice is a sheaf for the ph
topology. -/

/- Higher direct images along proper slice morphisms preserve the torsion `π⁻¹`
coefficient family. -/

/- Covering refinement from a ph covering of a slice object to an étale covering
refined by proper morphisms. -/

/- The ph/étale comparison on `Over S`, with proper morphisms and torsion `π⁻¹`
coefficients, satisfies the conditions of `TopologyComparison.Situation`. -/

end

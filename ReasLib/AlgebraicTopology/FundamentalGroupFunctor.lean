/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Algebra.Category.Grp.Basic
import ReasLib.AlgebraicTopology.FundamentalGroup

/-!
# The fundamental group functor

A map from the terminal space selects a basepoint, so `Under (⊤_ TopCat)`
models based spaces and basepoint-preserving maps. `fundamentalGroupFunctor`
sends a based space to its fundamental group and sends a based map to the
homomorphism obtained by composing loops with that map.

Maps homotopic relative to the basepoint induce the same homomorphism.
`fundamentalGroupFunctorQuotient` therefore factors the functor through the
categorical quotient by based homotopy.

## References

* J. Peter May, *A Concise Course in Algebraic Topology* (1999), Section 2.4.
-/

@[expose] public section

open CategoryTheory Limits ContinuousMap

universe u

noncomputable section

/-- The chosen basepoint of a based space in `Under (⊤_ TopCat.{u})` is the value of its
structure map at the unique point of the terminal space. -/
noncomputable def underTopBasepoint (X : Under (⊤_ TopCat.{u})) : X.right :=
  X.hom (TopCat.terminalIsoPUnit.{u}.inv PUnit.unit)

/-- A morphism of based spaces sends the chosen basepoint to the chosen basepoint. -/
-- Evaluate the commuting triangle at the unique point of the terminal space.
theorem fundamentalGroupFunctorMap_basepoint {X Y : Under (⊤_ TopCat.{u})} (f : X ⟶ Y) :
    f.right.hom (underTopBasepoint X) = underTopBasepoint Y := by
  change
    (X.hom ≫ f.right) (TopCat.terminalIsoPUnit.{u}.inv PUnit.unit) =
      Y.hom (TopCat.terminalIsoPUnit.{u}.inv PUnit.unit)
  rw [CategoryTheory.Under.w f]

/-- The identity morphism of a based space induces the identity homomorphism on its
fundamental group. -/
-- The induced map fixes each loop class in the vertex group, with trivial endpoint transport.
theorem fundamentalGroupFunctor_map_id (X : Under (⊤_ TopCat.{u})) :
    GrpCat.ofHom
        (FundamentalGroup.mapOfEq (𝟙 X : X ⟶ X).right.hom
          (fundamentalGroupFunctorMap_basepoint (𝟙 X : X ⟶ X))) =
      𝟙 (GrpCat.of (FundamentalGroup X.right (underTopBasepoint X))) := by
  have hhom :
      FundamentalGroup.mapOfEq (𝟙 X : X ⟶ X).right.hom
        (fundamentalGroupFunctorMap_basepoint (𝟙 X : X ⟶ X)) =
      MonoidHom.id (FundamentalGroup X.right (underTopBasepoint X)) := by
    ext γ
    refine Quotient.inductionOn γ ?_
    intro p
    have hmap :=
      FundamentalGroup.mapOfEq_apply
        (f := (𝟙 X : X ⟶ X).right.hom)
        (h := fundamentalGroupFunctorMap_basepoint (𝟙 X : X ⟶ X))
        (p := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
    change
      FundamentalGroup.mapOfEq (𝟙 X : X ⟶ X).right.hom
          (fundamentalGroupFunctorMap_basepoint (𝟙 X : X ⟶ X))
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)
    rw [hmap]
    rfl
  -- Convert the equality of group homomorphisms into equality in `GrpCat`.
  simpa using congrArg GrpCat.ofHom hhom

/-- The homomorphism induced by a composite of based-space morphisms is the composite
of their induced homomorphisms on fundamental groups. -/
-- Composition of quotient maps agrees with the successive endpoint transports in `mapOfEq`.
theorem fundamentalGroupFunctor_map_comp {X Y Z : Under (⊤_ TopCat.{u})} (f : X ⟶ Y) (g : Y ⟶ Z) :
    GrpCat.ofHom
        (FundamentalGroup.mapOfEq (f ≫ g).right.hom
          (fundamentalGroupFunctorMap_basepoint (f ≫ g))) =
      GrpCat.ofHom
          (FundamentalGroup.mapOfEq f.right.hom (fundamentalGroupFunctorMap_basepoint f)) ≫
        GrpCat.ofHom
          (FundamentalGroup.mapOfEq g.right.hom (fundamentalGroupFunctorMap_basepoint g)) := by
  have hhom :
      FundamentalGroup.mapOfEq (f ≫ g).right.hom
        (fundamentalGroupFunctorMap_basepoint (f ≫ g)) =
      (FundamentalGroup.mapOfEq g.right.hom (fundamentalGroupFunctorMap_basepoint g)).comp
        (FundamentalGroup.mapOfEq f.right.hom (fundamentalGroupFunctorMap_basepoint f)) := by
    ext γ
    refine Quotient.inductionOn γ ?_
    intro p
    change
      FundamentalGroup.mapOfEq (f ≫ g).right.hom (fundamentalGroupFunctorMap_basepoint (f ≫ g))
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
        ((FundamentalGroup.mapOfEq g.right.hom (fundamentalGroupFunctorMap_basepoint g)).comp
          (FundamentalGroup.mapOfEq f.right.hom (fundamentalGroupFunctorMap_basepoint f)))
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
    simp only [MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply]
    change
      ((Path.Homotopic.Quotient.mk p).map (g.right.hom.comp f.right.hom)).cast _ _ =
        ((((Path.Homotopic.Quotient.mk p).map f.right.hom).cast _ _).map g.right.hom).cast _ _
    simp only [Path.Homotopic.Quotient.map_comp, Path.Homotopic.Quotient.map_cast,
      Path.Homotopic.Quotient.cast_cast]
    rfl
  -- Convert the equality of underlying homomorphisms into equality in `GrpCat`.
  simpa using congrArg GrpCat.ofHom hhom

/-- The fundamental group defines a functor from based spaces in `Under (⊤_ TopCat.{u})`
to groups. -/
noncomputable def fundamentalGroupFunctor : Under (⊤_ TopCat.{u}) ⥤ GrpCat.{u} where
  obj X := GrpCat.of (FundamentalGroup X.right (underTopBasepoint X))
  map f :=
    GrpCat.ofHom (FundamentalGroup.mapOfEq f.right.hom (fundamentalGroupFunctorMap_basepoint f))
  map_id := fundamentalGroupFunctor_map_id
  map_comp := fundamentalGroupFunctor_map_comp

/-- The fundamental group functor maps a based-space morphism to its induced homomorphism
on fundamental groups, with endpoints transported along basepoint preservation. -/
theorem fundamentalGroupFunctor_map_eq {X Y : Under (⊤_ TopCat.{u})} (f : X ⟶ Y) :
    fundamentalGroupFunctor.map f =
      GrpCat.ofHom
        (FundamentalGroup.mapOfEq f.right.hom (fundamentalGroupFunctorMap_basepoint f)) :=
  rfl

/-- Based homotopy relation on morphisms of based spaces, i.e. homotopy relative to the chosen
basepoint. -/
def basedHomotopyRel : HomRel (Under (⊤_ TopCat.{u})) := fun X _ f g ↦
  Nonempty (HomotopyRel f.right.hom g.right.hom ({underTopBasepoint X} : Set X.right))

/-- Based-homotopic morphisms induce equal fundamental-group homomorphisms after transporting
their endpoints along the chosen basepoint equalities. -/
theorem fundamentalGroupFunctor_mapOfEq_eq_of_based_homotopy
    {X Y : Under (⊤_ TopCat.{u})} {f g : X ⟶ Y} (H : basedHomotopyRel f g) :
    FundamentalGroup.mapOfEq f.right.hom (fundamentalGroupFunctorMap_basepoint f) =
      FundamentalGroup.mapOfEq g.right.hom (fundamentalGroupFunctorMap_basepoint g) := by
  -- Unpack the based homotopy and specialize the singleton-relative statement at the chosen
  -- basepoint.
  obtain ⟨Hfg⟩ := H
  exact FundamentalGroup.mapOfEq_eq_of_homotopyRel_singleton Hfg
    (fundamentalGroupFunctorMap_basepoint f) (fundamentalGroupFunctorMap_basepoint g)

/-- The fundamental-group functor sends based-homotopic maps to the same homomorphism. -/
-- The homotopy fixes the chosen basepoint, so its track there is constant and the
-- corresponding basepoint change is the identity.
theorem fundamentalGroupFunctor_map_eq_of_based_homotopy
    {X Y : Under (⊤_ TopCat.{u})} {f g : X ⟶ Y} (H : basedHomotopyRel f g) :
    fundamentalGroupFunctor.map f = fundamentalGroupFunctor.map g := by
  -- Rewrite the functorial morphisms into their `mapOfEq` descriptions and use the based-homotopy
  -- equality proved above.
  rw [fundamentalGroupFunctor_map_eq f, fundamentalGroupFunctor_map_eq g,
    fundamentalGroupFunctor_mapOfEq_eq_of_based_homotopy H]

/-- The fundamental-group functor descends to the homotopy category of based spaces,
realized as the categorical quotient by based homotopy. -/
def fundamentalGroupFunctorQuotient : CategoryTheory.Quotient basedHomotopyRel.{u} ⥤ GrpCat.{u} :=
  CategoryTheory.Quotient.lift basedHomotopyRel fundamentalGroupFunctor
    (fun _ _ _ _ h ↦ fundamentalGroupFunctor_map_eq_of_based_homotopy h)

/-- Precomposing the descended fundamental-group functor with the projection to the
based homotopy category recovers the fundamental-group functor on based spaces. -/
theorem fundamentalGroupFunctorQuotient_spec :
    CategoryTheory.Quotient.functor basedHomotopyRel.{u} ⋙ fundamentalGroupFunctorQuotient =
      fundamentalGroupFunctor :=
  CategoryTheory.Quotient.lift_spec basedHomotopyRel fundamentalGroupFunctor
    (fun _ _ _ _ h ↦ fundamentalGroupFunctor_map_eq_of_based_homotopy h)

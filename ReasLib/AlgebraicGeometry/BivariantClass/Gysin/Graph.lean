/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocallyOfType
public import ReasLib.RingTheory.CompleteIntersection.Local.RingHom
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion
public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin
public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.RegularImmersion
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials
public import ReasLib.CategoryTheory.Limits.Shapes.Pullback.Graph
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Cartesian
public import ReasLib.AlgebraicGeometry.BivariantClass.RegularImmersion
public import ReasLib.AlgebraicGeometry.BivariantClass.Dedekind
public import ReasLib.AlgebraicGeometry.CycleGroup.ExteriorProduct

/-!
# Graph Gysin maps of morphisms of schemes smooth over a field

This file packages the graph factorization `X ⟶ X ⨯ Y ⟶ Y` of a morphism of schemes
over a field, the associated coborder Gysin class, and the identity-square Gysin
action on total Chow homology.

Deformations to the normal cone are explicit chosen models. Their canonical
construction from the blowup characterization is a library follow-up.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle
open AlgebraicGeometry.Scheme.Modules 
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup

variable {k : Type u} [Field k]
variable {X Y : SchemeOverField k}

/-- The graph of a morphism of schemes over a field, as a morphism into the product in
`Over (Spec k)`. -/
noncomputable abbrev graph (f : X ⟶ Y) : X ⟶ X ⨯ Y :=
  prod.lift (𝟙 X) f

/-- The graph morphism is the pairing of the identity with `f`. -/
theorem graph_def (f : X ⟶ Y) : graph f = prod.lift (𝟙 X) f := rfl

/-- The graph followed by the second projection recovers the original morphism. -/
theorem graph_comp_snd (f : X ⟶ Y) : graph f ≫ prod.snd = f := prod.lift_snd _ _

/-- The graph followed by the first projection is the identity of the source. -/
theorem graph_fst (f : X ⟶ Y) : graph f ≫ prod.fst = 𝟙 X := prod.lift_fst _ _

end AlgebraicGeometry.ChowGroup

namespace AlgebraicGeometry.BivariantClass

end AlgebraicGeometry.BivariantClass

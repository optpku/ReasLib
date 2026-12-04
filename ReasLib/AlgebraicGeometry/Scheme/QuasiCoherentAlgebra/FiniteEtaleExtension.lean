/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Definition
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Depth
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Basic

/-!
# The pushforward algebra for finite étale extension

For composable maps `V ⟶ U ⟶ X`, `finiteEtaleExtensionAlgebra_obj` equips
the direct image of the structure sheaf of `V` with its natural
`𝒪_X`-algebra structure. The construction uses the structure sheaf map
of the composite and is defined for arbitrary composable scheme morphisms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open RingedSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- The raw `𝒪_X`-algebra object given by the pushforward of `𝒪_V` along `π ≫ j`. -/
def finiteEtaleExtensionAlgebra_obj {U X V : Scheme.{u}} (j : U ⟶ X) (π : V ⟶ U) :
    Under (schemeCommRingSheaf X) :=
  Under.mk (RingedSpace.Hom.commRingSheafPushforwardMap (π ≫ j).toShHom)

end AlgebraicGeometry.Scheme

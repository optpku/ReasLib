/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Definition
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.Basic
public import ReasLib.RingTheory.CohenMacaulay.SerreCondition
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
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

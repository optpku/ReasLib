/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.CategoryTheory.Category.Preorder
public import ReasLib.AlgebraicGeometry.Scheme.LocallyClosedReduction
public import ReasLib.Order.Induced
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Colimit

/-!
# Admissible finite supports on a base change

The small preorder of locally closed subsets of `|X_V|` whose reduced induced
scheme is finite over `V`, together with an ambient open in which the subset is
closed. This is the index category of `colim_Z H_Z(F)`.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale
namespace FiniteSupport

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f]

/-- An admissible locally closed subset of `|X_V|`, together with an ambient open
in which it is closed, whose reduced induced scheme is finite over `V`. -/
structure AdmissiblePresentation (V : Y.Etale) where
  /-- The locally closed subset `Z ⊂ |X_V|`. -/
  subset : LocallyCloseds (baseChangeScheme f V)
  /-- An open of `X_V` containing `Z` as a closed subset. -/
  ambient : (baseChangeScheme f V).Opens
  /-- `Z` is contained in the ambient open. -/
  subset_le_ambient : (subset : Set (baseChangeScheme f V)) ⊆ ambient
  /-- `Z` is closed in the ambient open. -/
  isClosed_in_ambient :
    IsClosed (ambient.ι ⁻¹' (subset : Set (baseChangeScheme f V)))
  /-- The reduced induced scheme of `Z` is finite over `V`. -/
  [toBase_isFinite :
    IsFinite (LocallyClosedReduction.ι subset ≫ baseChangeToBase f V)]

/-- A locally closed subset is contained in its coborder ambient open. -/
theorem subset_le_ambientOpen {W : Scheme.{u}} (Z : LocallyCloseds W) :
    (Z : Set W) ⊆ LocallyClosedReduction.ambientOpen Z :=
  subset_coborder

/-- A locally closed subset is closed in its coborder ambient open. -/
theorem isClosed_in_ambientOpen {W : Scheme.{u}} (Z : LocallyCloseds W) :
    IsClosed ((LocallyClosedReduction.ambientOpen Z).ι ⁻¹' (Z : Set W)) :=
  isClosed_preimage_val_coborder

/-- The scheme morphism `X_{V'} ⟶ X_V` induced by a morphism of étale
`Y`-schemes. -/
def baseChangeSchemeMap {V' V : Y.Etale} (g : V' ⟶ V) :
    baseChangeScheme f V' ⟶ baseChangeScheme f V :=
  ((smallEtalePullback f).map g).left

/-- Base change of étale `Y`-schemes acts on `X_V` by the underlying morphism of
`smallEtalePullback`. -/
theorem baseChangeSchemeMap_eq {V' V : Y.Etale} (g : V' ⟶ V) :
    baseChangeSchemeMap f g = ((smallEtalePullback f).map g).left :=
  rfl

end FiniteSupport
end AlgebraicGeometry.Scheme.Etale

end

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.DeRham.Terms
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Differentials

/-!
# Coefficient maps for de Rham reduction

For a scheme morphism `j : Z ⟶ Y`, `coefficientAdjoint` sends a map
from the pullback of a module sheaf `M` to a module sheaf `N` on `Z`
to the corresponding map from `M` to the pushforward of `N` along `j`.
When `j` is a closed immersion and `N` is the pullback of `M`, the
identity on the pullback gives the map that restricts coefficients to the
closed subscheme, including extension of scalars along the structure-sheaf map.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules.DeRham

universe u

namespace AlgebraicGeometry.Scheme.Modules.DeRham.Reduction

variable {A : Type u} [CommRing A] {Y Z : Scheme.{u}}
variable (f : Y ⟶ Spec (.of A)) (j : Z ⟶ Y)
variable (M : Y.Modules) (N : Z.Modules)

/-- The actual quotient/restriction map of coefficients, as a map to the
pushforward of the pulled module. The pullback includes extension of scalars. -/
noncomputable def coefficientAdjoint
    (i : (Scheme.Modules.pullback j).obj M ⟶ N) :
    M ⟶ (Scheme.Modules.pushforward j).obj N :=
  (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv M N i

end AlgebraicGeometry.Scheme.Modules.DeRham.Reduction

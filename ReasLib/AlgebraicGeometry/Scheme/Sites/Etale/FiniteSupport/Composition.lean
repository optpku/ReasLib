/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Admissible
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.Composition

/-!
# Transport of finite-support data along a composition identification

For composable scheme morphisms `f' : X ⟶ Y'` and `g : Y' ⟶ Y`, the site
isomorphism `smallEtalePullbackCompIso f' g` identifies `X_V` with `X_{V'}`.
Admissible locally closed supports finite over `V` transport to admissible
supports finite over `V'`, using separatedness of `g` for finiteness of
`Z → V'`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y' Y : Scheme.{u}} (f' : X ⟶ Y') (g : Y' ⟶ Y)
variable [LocallyQuasiFinite f'] [LocallyQuasiFinite (f' ≫ g)]
variable [IsSeparated g]

/-- The scheme morphism `X_V ⟶ X_{V'}` underlying the inverse of
`smallEtalePullbackCompIso f' g` at an étale `Y`-scheme `V`. -/
def compSchemeMap (V : Y.Etale) :
    baseChangeScheme (f' ≫ g) V ⟶
      baseChangeScheme f' ((smallEtalePullback g).obj V) :=
  ((smallEtalePullbackCompIso f' g).inv.app V).left

namespace FiniteSupport

end FiniteSupport

end AlgebraicGeometry.Scheme.Etale

end

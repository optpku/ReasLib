/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.StandardEtale
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Local

/-!
# Standard étale neighborhoods of scheme morphisms

This file gives the canonical morphisms attached to a standard étale presentation and records
the local immersion descriptions of morphisms that are unramified or étale at a point.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- The canonical morphism from a standard étale affine scheme over an affine open `V` to the
affine line over `V`, obtained by evaluating its polynomial coordinate at `P.X`. -/
noncomputable def StandardEtalePair.toAffineLine
    (V : S.affineOpens) (P : StandardEtalePair Γ(S, (V : S.Opens))) :
    Spec (CommRingCat.of P.Ring) ⟶
      Spec (CommRingCat.of (Polynomial Γ(S, (V : S.Opens)))) :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval P.X).toRingHom)

/-- The structure morphism from a standard étale affine scheme to the affine open over which its
presentation is defined. -/
noncomputable def StandardEtalePair.toAffineOpen
    (V : S.affineOpens) (P : StandardEtalePair Γ(S, (V : S.Opens))) :
    Spec (CommRingCat.of P.Ring) ⟶ (V : S.Opens).toScheme :=
  P.toAffineLine V ≫
    Spec.map (CommRingCat.ofHom Polynomial.C) ≫ V.2.isoSpec.inv

namespace Scheme.Hom.UnramifiedAt

end Scheme.Hom.UnramifiedAt

namespace Scheme.Hom.EtaleAt

end Scheme.Hom.EtaleAt

end AlgebraicGeometry

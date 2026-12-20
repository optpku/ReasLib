/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.IndQuasiAffine.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiAffine.Basic

/-!
# Ind-Quasi-Affine Scheme Morphisms

This file defines ind-quasi-affineness for scheme morphisms and the
compact-open quasi-affineness criterion used to characterize it.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

namespace Hom

/-- A scheme morphism is quasi-affine on compact opens if its restriction from
every quasi-compact open subscheme of its source is quasi-affine. -/
def IsQuasiAffineOnCompactOpens {X Y : Scheme.{u}} (g : X ⟶ Y) : Prop :=
  ∀ (U : X.Opens), IsCompact (U : Set X) → QuasiAffineHom (U.ι ≫ g)

end Hom

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry

/-- A scheme morphism is ind-quasi-affine if the inverse image of every affine
open subscheme of its target is ind-quasi-affine. -/
abbrev IndQuasiAffineHom {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  targetAffineLocally
    (fun {Z T : Scheme} (_ : Z ⟶ T) ↦ Z.IsIndQuasiAffine) f

end AlgebraicGeometry

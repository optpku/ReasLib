/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Differentials.Transitivity
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.OpenSubset
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derivation.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AtlasGroupoid
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Pullback
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Module.Quasicoherent
public import Mathlib.RingTheory.FreeRing
public import Mathlib.CategoryTheory.Sites.Point.Map
public import ReasLib.Algebra.Category.CommRing.Sheaf.Internal
public import ReasLib.Algebra.Category.Ring.Sheaf.LocalHom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing

/-!
# Étale descent of relative differentials

Relative differentials descend from an étale atlas. They can be presented by scheme
relative differentials when the target is a scheme, by the transitivity cokernel for
an arbitrary target, or by relative differentials in an étale-vertical presentation square.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty Opposite ConcreteCategory
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.QCoh
open scoped AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Differentials

variable {S : Scheme.{u}}

/-- The morphism of schemes over `S` recovered from `φ ≫ f : ofOver U ⟶ ofOver Y`. -/
def atlasOver {X : AlgebraicSpace S} {U Y : Over S}
    (f : X ⟶ ofOver Y) (φ : ofOver U ⟶ X) : U ⟶ Y :=
  Yoneda.fullyFaithful.preimage (φ ≫ f : yoneda.obj U ⟶ yoneda.obj Y)

/-- The atlas morphism to the target scheme is the Yoneda preimage of `φ ≫ f`. -/
theorem atlasOver_eq {X : AlgebraicSpace S} {U Y : Over S}
    (f : X ⟶ ofOver Y) (φ : ofOver U ⟶ X) :
    atlasOver f φ = Yoneda.fullyFaithful.preimage (φ ≫ f : yoneda.obj U ⟶ yoneda.obj Y) :=
  rfl

end Differentials
end Hom
end AlgebraicSpace
end AlgebraicGeometry

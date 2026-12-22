/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Limits
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Fiber
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.Separated
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianPullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Separated
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.ConstantPullback
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Map
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.InverseImageStalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.PresheafPushforward
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Stalk
public import
  ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Abelian

/-!
# Composition of locally quasi-finite compact-support direct images

Mixed composition comparisons on an affine-over-affine covering descend to
mutually inverse natural transformations. The resulting composition isomorphism
is compatible with separated composition, geometric stalks, associativity,
and cartesian base change.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.GeometricPoint

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
variable [LocallyQuasiFinite f] [LocallyOfFiniteType f]
variable [LocallyQuasiFinite g] [LocallyOfFiniteType g]

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private dependency of the public descended maps.
set_option backward.privateInPublic true in
/-- Pullback of the affine cover of `Z` along `g`, as an open covering of `Y`. -/
private def separatedSourceCoverPullback : OpenCover.{u} Y :=
  Z.affineCover.pullback₁ g

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private dependency of the public descended maps.
set_option backward.privateInPublic true in
/-- Canonical affine-over-affine open covering of the source of `g`. -/
private def separatedSourceCoverOpenCover : OpenCover.{u} Y :=
  (OpenCover.affineRefinement (separatedSourceCoverPullback g)).openCover

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private dependency of the public descended maps.
set_option backward.privateInPublic true in
/-- Members of the canonical affine-over-affine covering of the source of `g`. -/
private def separatedSourceCover : (separatedSourceCoverOpenCover g).I₀ → Y.Opens :=
  fun i ↦ ((separatedSourceCoverOpenCover g).f i).opensRange

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private dependency of the public descended maps.
set_option backward.privateInPublic true in
/-- Preimage covering of `X` associated to `separatedSourceCover g`. -/
private abbrev sourceCover : (separatedSourceCoverOpenCover g).I₀ → X.Opens :=
  fun i ↦ f ⁻¹ᵁ separatedSourceCover g i

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private dependency of the public descended maps.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private dependency of the public descended maps.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private dependency of the public descended maps.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private dependency of the public descended maps.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private dependency of the public descended maps.

variable [HasCoproducts.{u} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})]

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private dependency of the public descended maps.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private dependency of the public descended maps.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private dependency of the public descended maps.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private dependency of the public descended maps.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private dependency of the public descended maps.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose the private descent construction in this public map.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private dependency of the public descended maps.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private dependency of the public descended maps.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose the private descent construction in this public map.

variable (zbar : GeometricPoint Z)

section separated

variable [IsSeparated f] [IsSeparated g]

end separated

section mixed

variable [IsSeparated g]

end mixed

section assoc

variable {T : Scheme.{u}} (h : Z ⟶ T)
variable [LocallyQuasiFinite h] [LocallyOfFiniteType h]
variable [HasCoproducts.{u} (Sheaf T.smallEtaleTopology AddCommGrpCat.{u})]

end assoc

section baseChange

variable {X' Y' Z' : Scheme.{u}}
variable (f' : X' ⟶ Y') (g' : Y' ⟶ Z') (a : Z' ⟶ Z) (b : Y' ⟶ Y) (c : X' ⟶ X)
variable (h_upper : IsPullback c f' f b) (h_lower : IsPullback b g' g a)
variable [LocallyQuasiFinite f'] [LocallyOfFiniteType f']
variable [LocallyQuasiFinite g'] [LocallyOfFiniteType g']
variable [HasCoproducts.{u} (Sheaf Z'.smallEtaleTopology AddCommGrpCat.{u})]

end baseChange

end AlgebraicGeometry.Scheme.Etale

end

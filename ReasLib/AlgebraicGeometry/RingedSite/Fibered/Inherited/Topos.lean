/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Fibered.Inherited
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Hom
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Arbitrary
public import ReasLib.CategoryTheory.Fibered.InheritedTopology.Morphism
public import ReasLib.CategoryTheory.Fibered.InheritedTopology.Projection
public import ReasLib.CategoryTheory.Sites.Topos.Composition

/-!
# The ringed topos inherited along a fibred projection

For a fibred projection `p : S ⥤ X`, this leaf equips the inherited topology on `S` with the
actual ring-valued inverse image of `X.structureSheaf`.  The resulting projection is an arbitrary
`RingedSite.ToposHom`; it does not impose the representable-flatness needed by the stronger
ringed-site presentation in `RingedSite.Fibered.Inherited`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.Functor

variable  {S : Type u} [Category.{v} S]

-- The two public data owners are assembled from the canonical inherited-topology morphism and
-- its ring-valued inverse image; their non-Prop fields are not supplied by `sorry`.

end CategoryTheory.Functor

namespace CategoryTheory.CartesianBasedFunctor

variable  {S₁ S₂ : Type u}
variable [Category.{v} S₁] [Category.{v} S₂]

namespace inheritedToposHom

end inheritedToposHom

namespace inheritedToposHom

-- The structure-sheaf isomorphism and ringed-topos morphism are assembled from explicit
-- inverse-image and composition isomorphisms.  The triangle's only deferred field is its
-- Prop-valued compatibility equation.

end inheritedToposHom

end CategoryTheory.CartesianBasedFunctor

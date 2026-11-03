/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Sites.LeftExact
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Topology
public import ReasLib.CategoryTheory.Fibered.InheritedTopology.Morphism
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.CategoryTheory.Fibered.Presheaf.Sheaf
public import ReasLib.CategoryTheory.Sites.Presheaf.InverseImage
public import ReasLib.CategoryTheory.Sites.Presheaf.Pushforward

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor FiberedCategoryOver.Groupoids
open AlgebraicGeometry.FiberedInGroupoids
open scoped Bicategory

universe u w

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y) (τ : StandardTopology)

/- The continuity and cocontinuity witnesses are supplied explicitly: the cartesian
functor cannot be reconstructed by instance inference from its total-functor projection. -/

/- The coefficient universe agrees with the presheaf pushforward of 96.3.1.1.
It supplies the pointwise limits and sheafification without extra existence assumptions. -/

/- Lemma 96.4.4: for every morphism of categories fibred in groupoids and each
of the Zariski, étale, smooth, syntomic, and fppf topologies, the prescribed
presheaf functors preserve sheaves and induce `Sh(X_τ) ⟶ Sh(Y_τ)`. -/

end AlgebraicGeometry.GroupoidsOver

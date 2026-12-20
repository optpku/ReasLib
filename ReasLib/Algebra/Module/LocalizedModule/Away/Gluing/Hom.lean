/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.CommSq
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Morphisms of Principal-Open Module Gluing Data

This leaf packages compatible maps between local pieces.  The pairwise overlap
square implies that the coordinatewise map preserves compatible families, and
therefore induces a map of glued modules.
-/

@[expose] public section

open CategoryTheory
open scoped ModuleCat.Algebra

universe u v w

namespace LocalizedModule.Away.Gluing

variable {R : Type u} [CommRing R]
variable {ι : Type w}
variable {f : ι → R}

/-- Tag `00EK`: a morphism of principal-open module gluing data.  Its local
maps commute with all overlap identifications. -/
@[stacks 00EK "principal-open module gluing morphism"]
structure Hom (X Y : Gluing f) where
  /-- The map on the local module over each principal open. -/
  hom : ∀ i : ι, X.localModule i ⟶ Y.localModule i
  /-- Naturality of the local maps on each pairwise overlap, as a square of
  modules over the overlap localization ring. -/
  comm : ∀ i j : ι,
    CommSq
      (ModuleCat.ofHom <| LocalizedModule.map (Submonoid.powers (f i * f j))
        ((hom i).hom.restrictScalars R))
      (X.overlapIso i j).hom
      (Y.overlapIso i j).hom
      (ModuleCat.ofHom <| LocalizedModule.map (Submonoid.powers (f i * f j))
        ((hom j).hom.restrictScalars R))

namespace Hom

variable {X Y : Gluing f} (φ : Hom X Y)

/-- The underlying base-ring-linear map on the family of local sections. -/
@[stacks 00EK "principal-open gluing morphism family map"]
def familyMap :
    (∀ i : ι, X.localModule i) →ₗ[R] ∀ i : ι, Y.localModule i :=
  LinearMap.piMap fun i ↦ (φ.hom i).hom.restrictScalars R

/-- The coordinatewise map on the pairwise-overlap families induced by a
gluing morphism. -/
@[stacks 00EK "principal-open gluing morphism overlap family map"]
noncomputable def overlapMap :
    (∀ i : ι, ∀ j : ι,
        LocalizedModule.Away (f i * f j) (X.localModule i)) →ₗ[R]
      ∀ i : ι, ∀ j : ι,
        LocalizedModule.Away (f i * f j) (Y.localModule i) :=
  LinearMap.piMap fun i ↦ LinearMap.piMap fun j ↦
    LocalizedModule.Away.map (f i * f j) ((φ.hom i).hom.restrictScalars R)

end Hom

end LocalizedModule.Away.Gluing

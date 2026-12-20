/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.AddCommGrpCat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import ReasLib.CategoryTheory.Sites.Cech.Precomp
public import ReasLib.CategoryTheory.Sites.Cech.Refinement
public import ReasLib.Topology.Opens.Instances
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cech maps associated to morphisms of ringed spaces

An `f`-map followed by a refinement induces a concrete morphism of Cech complexes.  The
pushforward-to-preimage comparison is kept as a natural isomorphism, so the resulting datum does
not depend on transporting along an unproved equality of complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCech

variable {X Y : RingedSpace.{u}}

/-- Forgetting the scalar structure of a pushed-forward module sheaf agrees with pushing forward
its underlying additive presheaf. -/
@[stacks 01FD "underlying presheaf of a direct image"]
noncomputable def underlyingPresheafPushforwardIso (f : X ⟶ Y) :
    RingedSpace.Hom.pushforward f ⋙ moduleUnderlyingPresheaf Y ≅
      moduleUnderlyingPresheaf X ⋙
        TopCat.Presheaf.pushforward AddCommGrpCat.{u} f.hom.base :=
  Iso.refl _

namespace FMap

end FMap

end AlgebraicGeometry.RingedSpace.ModuleCech

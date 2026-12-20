/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Affine
public import Mathlib.CategoryTheory.Sites.Over

/-!
# Basic big syntomic slice API

This leaf owns the topology-specific categorical data attached to a morphism of
schemes on the big syntomic slice sites.  Sheaf-level constructions are kept in
`Sites.Syntomic.Big` so applications that only need the slice adjunction do not
pay for the sheaf machinery.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Syntomic
namespace Big

variable {S T : Scheme.{u}}

/-- Postcomposition on the big syntomic slice categories. -/
abbrev map (f : T ⟶ S) : Over T ⥤ Over S :=
  Over.map f

/-- Pullback on the big syntomic slice categories. -/
abbrev pullback (f : T ⟶ S) : Over S ⥤ Over T :=
  Over.pullback f

/-- The canonical postcomposition-pullback adjunction on big syntomic slices. -/
abbrev mapPullbackAdjunction (f : T ⟶ S) :
    map f ⊣ pullback f :=
  Over.mapPullbackAdj f

end Big
end Syntomic
end Scheme
end AlgebraicGeometry

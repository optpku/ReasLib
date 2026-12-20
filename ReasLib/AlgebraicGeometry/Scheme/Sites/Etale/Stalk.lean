/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint

/-!
# Geometric stalks on the small étale site

A geometric point, given by a morphism from the spectrum of an
algebraically closed field, determines a point of the small étale site.
The stalk of a presheaf of sets is its fiber at that site point, computed
as the colimit of its values over pointed étale neighborhoods.
-/

open CategoryTheory Opposite
open AlgebraicGeometry

@[expose] public section

universe u

variable {S : Scheme.{u}}

namespace AlgebraicGeometry.Scheme.GeometricPoint

/-- A geometric point of a scheme determines the canonical point of its small étale site. -/
noncomputable def toSmallEtalePoint (s : GeometricPoint S) :
    (smallEtaleTopology S).Point :=
  @Scheme.pointSmallEtale S s.K inferInstance
    (@IsSepClosed.of_isAlgClosed s.K inferInstance s.isAlgClosed) s.hom

end AlgebraicGeometry.Scheme.GeometricPoint

namespace AlgebraicGeometry.Scheme.Etale

/-- The stalk of a presheaf on the small étale site at a geometric point is the
presheaf fiber of the associated small-étale point, namely the colimit over
pointed étale neighborhoods. -/
noncomputable abbrev stalk (s : Scheme.GeometricPoint S)
    (F : S.Etaleᵒᵖ ⥤ Type u) : Type u :=
  (@Scheme.pointSmallEtale S s.K inferInstance
    (@IsSepClosed.of_isAlgClosed s.K inferInstance s.isAlgClosed) s.hom).presheafFiber.obj F

end AlgebraicGeometry.Scheme.Etale

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small
public import Mathlib.CategoryTheory.Adjunction.CompositionIso

/-!
# Glueing sheaves on small étale sites

A sheaf on the big étale site of a scheme determines a sheaf on the small
étale site of every scheme over the base. This module packages the compatible
systems obtained in this way and their componentwise morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.SmallGlueing

variable {S : Scheme.{u}}

/-- Pullback of Type-valued sheaves along base change on small étale sites. -/
noncomputable def pullback {T T' : Over S} (f : T' ⟶ T) :
    Sheaf T.left.smallEtaleTopology (Type (u + 1)) ⥤
      Sheaf T'.left.smallEtaleTopology (Type (u + 1)) :=
  (smallEtalePullback f.left).sheafPullback (Type (u + 1))
    T.left.smallEtaleTopology T'.left.smallEtaleTopology

namespace Object

end Object

namespace Hom

end Hom

namespace Object

end Object

end AlgebraicGeometry.Scheme.Etale.SmallGlueing

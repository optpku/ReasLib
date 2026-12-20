/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.FixedInterior
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite

/-!
# Morphisms of compactifications over the base

For two compactifications of a fixed interior over `S`, a morphism induces a map
between their ambient schemes. `ambientMap_comp_structure` expresses that this map
is over `S`: composing it with the target structure map gives the source
structure map.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Compactification

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Compactification.Of

/-- A morphism of compactifications commutes with the structure maps. -/
theorem ambientMap_comp_structure {S : Scheme.{u}} {X : Over S}
    {P Q : Of S X} (φ : P ⟶ Q) :
    ambientMap φ ≫ Q.obj.right.hom = P.obj.right.hom :=
  Over.w φ.hom.right

end AlgebraicGeometry.Scheme.Compactification.Of

end

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points

/-! # Represented pullbacks of representable morphisms of algebraic spaces -/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- The projection to the source space from the scheme representing a pullback along a scheme. -/
def representablePullbackFst {f : X ⟶ Y} (hf : yoneda.relativelyRepresentable f)
    {V : Over S} (g : ofOver V ⟶ Y) : ofOver (hf.pullback g) ⟶ X :=
  hf.fst g

/-- The projection to the base scheme from the scheme representing a pullback. -/
def representablePullbackSnd {f : X ⟶ Y} (hf : yoneda.relativelyRepresentable f)
    {V : Over S} (g : ofOver V ⟶ Y) :
    ofOver (hf.pullback g) ⟶ ofOver V :=
  ofOverMap (hf.snd g)

end AlgebraicGeometry.AlgebraicSpace.Modules

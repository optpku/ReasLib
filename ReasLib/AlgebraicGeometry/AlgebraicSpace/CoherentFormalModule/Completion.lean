/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CoherentFormalModule.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Completion of coherent modules on algebraic spaces

The completion functor sends a coherent module `F` to the inverse system of
ideal-power quotients `n ↦ F / I ^ n F`. Object and morphism data are built
from those cokernels; coherence and the formal-module axioms are recorded
separately.
-/

@[expose] public section

open CategoryTheory Opposite CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CoherentCompletion

variable {S : Scheme.{u}} {X : AlgebraicSpace S} 

end AlgebraicGeometry.AlgebraicSpace.CoherentCompletion

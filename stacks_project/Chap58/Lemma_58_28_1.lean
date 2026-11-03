/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Resolution.Dualizing
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InternalHom.AffineComparison
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.RingedSpace.ModuleDerived
open AlgebraicGeometry.Scheme.Hom.NormalizedDualizingComplex
open scoped AlgebraicGeometry

universe u

/- Lemma 58.28.1 (1): if a two-dimensional Noetherian normal local Nagata domain with a
dualizing module has a resolution whose dualizing module is the sheaf associated to an effective
Cartier divisor supported on the exceptional fibre, then it defines a rational singularity. -/

/- Lemma 58.28.1 (2): under the same hypotheses, if the resolution is minimal, then the
effective Cartier divisor representing its dualizing module is zero. -/

/- A resolution minimality predicate is characterized by its factorization property. -/
#check (AlgebraicGeometry.IsMinimalResolution :
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsNoetherian Y] [IsIntegral Y] [IsResolution f], Prop)


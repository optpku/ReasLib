/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fppf.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.NegativeExt

/-!
# Hom functor of derived pullbacks over the vanishing locus

On algebraic spaces over the negative Ext vanishing subspace `W ⊂ Y`, the
assignment `V ↦ Hom_{𝒪_{X_V}}(K_V, E_V)` is a contravariant functor. Its
restriction to schemes over `W` is the comparison target of
`IsAffineFinitePresentationOver`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived

variable {S : Scheme.{u}}

variable {X Y : AlgebraicSpace S}

variable (f : X ⟶ Y)  [Flat f] [FinitePresentation f]

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived

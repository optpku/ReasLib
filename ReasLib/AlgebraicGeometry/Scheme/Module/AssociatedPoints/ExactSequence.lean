/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk
public import ReasLib.RingTheory.Ideal.AssociatedPrime.ExactSequence
public import ReasLib.Topology.Sheaves.Abelian.Sheafification

/-!
# Associated Points in Exact Sequences

This module relates the associated points of the terms in a short exact complex of
quasi-coherent modules on a scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {S : ShortComplex X.Modules}

end AlgebraicGeometry.Scheme.Modules

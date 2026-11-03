/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Topology.Clopen
public import ReasLib.AlgebraicGeometry.ChernClass.ProjectiveBundle
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.AssociatedSheaf
public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped BigOperators

noncomputable section

universe u v w x

namespace AlgebraicGeometry.ChernClass

/-- The open complement of a clopen subscheme. -/
def clopenComplement {X : Scheme.{u}} (U : X.Opens)
    (hU : IsClopen (U : Set X)) : X.Opens :=
  ⟨(U : Set X)ᶜ, hU.compl.isOpen⟩

namespace CohomologyTheory

end CohomologyTheory

end AlgebraicGeometry.ChernClass

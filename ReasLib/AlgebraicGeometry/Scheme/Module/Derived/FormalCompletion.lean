/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.InverseSystem
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Pullbacks

@[expose] public section

/-!
# Derived module systems on a formal completion

This module bundles compatible pseudo-coherent derived modules on the base-change
stages of a scheme over the limit of a sequential inverse system of rings.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.FormalCompletion

namespace System

variable {A : SequentialInverseSystem CommRingCat.{u}} {A_lim : LimitCone A}
variable {X : Scheme.{u}} {f : X ⟶ Spec A_lim.cone.pt}
variable {Xn : ℕ → Scheme.{u}} {p : ∀ n, Xn n ⟶ X}
variable {q : ∀ n, Xn n ⟶ Spec (A.obj (Opposite.op n))}
variable {i : ∀ n, Xn n ⟶ Xn (n + 1)}
variable [IsProper f] [Flat f] [Scheme.Hom.FinitePresentation f]

end System

end AlgebraicGeometry.Scheme.ModuleDerived.FormalCompletion

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.DirectSum.Module
public import ReasLib.AlgebraicGeometry.WeilCohomology.Trace
public import ReasLib.Topology.KrullDimension.Equidimensional
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Properties
public import ReasLib.AlgebraicGeometry.ChowMotive.Duality
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Affine
public import ReasLib.AlgebraicGeometry.ChowGroup.TotalFundamental

/-!
# External Tate twists in classical Weil cohomology

This module provides names for a fixed external Tate twist of a singly graded
cohomology space and for the exterior product on these twists. The twist is a
slice at a fixed Tate degree, and the exterior product adds the Tate degrees
of its two inputs.
-/

@[expose] public section

noncomputable section

universe u v w x y z

namespace WeilCohomology

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct

namespace SchemeClassicalTheory

/-- A fixed external Tate twist of a singly graded total space. -/
abbrev twistSlice := @Tate.Twist

/-- The exterior product on fixed external twists. -/
abbrev twistSliceTensorMap := @Tate.tensorMap

end SchemeClassicalTheory

namespace SchemeClassicalTheory

variable {k : Type u} [Field k]
variable {F : Type v} [Field F] [CharZero F]
variable {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
variable {V : Type w} [Category.{z} V]
variable {dimension : V → ℕ} {product : V → V → V}
variable {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
variable {point : V} {H : V → Type x} {CH : V → Type y}
variable [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, CommRing (CH X)]
variable {Hgrade : ∀ X, ℤ → Submodule F (H X)}
variable {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)}
variable [∀ X, GradedAlgebra (Hgrade X)] [∀ X, GradedAlgebra (CHgrade X)]
variable {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
variable {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}

section ExternalTwists

end ExternalTwists

end SchemeClassicalTheory

end WeilCohomology

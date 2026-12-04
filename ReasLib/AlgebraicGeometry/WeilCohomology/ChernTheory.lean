/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChernClass.Theory
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback
public import ReasLib.AlgebraicGeometry.WeilCohomology.CycleClass.ClosedSubscheme
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.AxiomA8

/-!
# Diagonal classes in Chow theory

The predicate `IsDiagonalCycle` expresses that a homogeneous class of degree
`d` on `X × X` is the pushforward of the degree-zero unit of the Chow ring
of `X` along a specified diagonal. The module brings this construction into
the setting of cycle classes and Chern classes for Weil cohomology.
-/

@[expose] public section

noncomputable section

universe u v w x y z q

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped BigOperators TensorProduct

namespace WeilCohomology

namespace ChernTheory

section ExternalTwists

variable {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    
    {H : V → Type q} [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]

end ExternalTwists

namespace CycleClass

end CycleClass

/-- A homogeneous Chow class is the canonical pushforward of the fundamental
class along a represented diagonal. -/
def IsDiagonalCycle
    {V : Type w} [Category.{z} V] {product : V → V → V}
    {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    (cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y)
    {X : V} (d : ℕ) (diagonal : X ⟶ product X X)
    (z : CHgrade (product X X) d) : Prop :=
  (z : CH (product X X)) = cyclePushforward diagonal (1 : CHgrade X 0)

namespace InitialAxioms

end InitialAxioms

namespace Axioms

end Axioms

end ChernTheory
end WeilCohomology

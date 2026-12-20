/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil

/-!
# Pushforward in pre-Weil cohomology

For a morphism `f : X ⟶ Y` between nonempty equidimensional objects, a
source class `a` defines a functional on target cohomology by sending `b`
to the trace on `X` of `f⁎ b · a`. Contracting this functional with the
second factor of the diagonal tensor of `Y` gives the cohomological
pushforward of `a`. The twisted version transports this map to the
external dimension twists using the supplied Tate coordinates.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v w

namespace WeilCohomology.PreWeilTheory

/-- The functional on target cohomology obtained by pulling back, multiplying by a source
class, and integrating over the source. -/
noncomputable def pushforwardFunctional
    {F : Type u} [Field F] [CharZero F]
    {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type v} [Category.{v} V] {H Picard Cycle : V → Type w}
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    [∀ X, AddCommGroup (Picard X)] [∀ X, Ring (Cycle X)]
    (T : PreWeilTheory F TateLine V H Picard Cycle) {X Y : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (f : X ⟶ Y) :
    H X →ₗ[F] (H Y →ₗ[F] F) :=
  (((LinearMap.mul F (H X)).flip).compl₁₂
    LinearMap.id (T.pullback f).toLinearMap).compr₂ (T.integral hX)

/-- Contract a functional against the second factor of the diagonal tensor. -/
noncomputable def diagonalContraction
    {F : Type u} [Field F] [CharZero F]
    {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type v} [Category.{v} V] {H Picard Cycle : V → Type w}
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    [∀ X, AddCommGroup (Picard X)] [∀ X, Ring (Cycle X)]
    (T : PreWeilTheory F TateLine V H Picard Cycle) {Y : V} {d : ℕ}
    (hY : T.IsNonemptyEquidimensional Y d) :
    (H Y →ₗ[F] F) →ₗ[F] H Y :=
  (TensorProduct.rid F (H Y)).toLinearMap.comp
    ((LinearMap.applyₗ (T.diagonalTensor hY)).comp
      (LinearMap.lTensorHom (H Y)))

/-- Cohomological pushforward obtained from the diagonal tensor and the trace pairing. -/
noncomputable def pushforward
    {F : Type u} [Field F] [CharZero F]
    {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type v} [Category.{v} V] {H Picard Cycle : V → Type w}
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    [∀ X, AddCommGroup (Picard X)] [∀ X, Ring (Cycle X)]
    (T : PreWeilTheory F TateLine V H Picard Cycle) {X Y : V} {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) (f : X ⟶ Y) :
    H X →ₗ[F] H Y :=
  (T.diagonalContraction hY).comp (T.pushforwardFunctional hX f)

/-- Pushforward on external dimension twists, in the supplied Tate coordinates. Coordinate adapter using the chosen Tate coordinates; canonical external
compatibility and coherence are tracked by RL-2195. -/
def twistedPushforward
    {F : Type u} [Field F] [CharZero F]
    {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type v} [Category.{v} V] {H Picard Cycle : V → Type w}
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    [∀ X, AddCommGroup (Picard X)] [∀ X, Ring (Cycle X)]
    (T : PreWeilTheory F TateLine V H Picard Cycle)
    {X Y : V} {d e : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) (f : X ⟶ Y) :
    T.twistedCohomology X d →ₗ[F] T.twistedCohomology Y e :=
  Tate.map T.tateLine_rank (T.pushforward hX hY f) d e

end WeilCohomology.PreWeilTheory

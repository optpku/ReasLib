/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.RingHom.IndZariski
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.Order.DirectedInverseSystem
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Category.Profinite.Basic
public import Mathlib.Topology.DiscreteQuotient
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Filtered colimits of function rings on discrete quotients

For a commutative ring `k` and a topological space `T`, `functionColimit k T`
is the filtered colimit of the rings of `k`-valued functions on the discrete
quotients of `T`. A refinement gives a map from the finer quotient to the
coarser one, so precomposition sends functions in the opposite direction.
When `T` is compact, these quotients are finite.

Constant functions give the colimit its canonical `k`-algebra structure.
A continuous map from `T` to a finite Hausdorff space also induces a ring map
from the function ring on that space into the colimit.
-/

@[expose] public section

universe u v w x

open DiscreteQuotient
open CategoryTheory Limits

namespace RingHom.IndZariski

/-- Precomposition of function rings along a map of index types. -/
def functionRingMap {k : Type u} [CommRing k] {X : Type v} {Y : Type w} (φ : Y → X) :
    (X → k) →+* (Y → k) :=
  RingHom.pi fun y ↦ Pi.evalRingHom (fun _ ↦ k) (φ y)

/-- The underlying point-set of a discrete quotient, used as a function-ring domain. -/
abbrev pointType {T : Type v} [TopologicalSpace T] (S : DiscreteQuotient T) : Type v :=
  S

/-- Precomposition along a comparison of discrete quotients gives the transition
map in the opposite-order diagram of function rings. -/
def functionRingMap_ofLE (k : Type u) [CommRing k] {T : Type v} [TopologicalSpace T]
    {S₁ S₂ : (DiscreteQuotient T)ᵒᵈ} (h : S₁ ≤ S₂) :
    (pointType (OrderDual.ofDual S₁) → k) →+* (pointType (OrderDual.ofDual S₂) → k) :=
  functionRingMap (ofLE (OrderDual.ofDual_le_ofDual.mpr h))

/-- The filtered colimit of the function rings on the discrete quotients of a space.
These quotients are finite when the space is compact. -/
noncomputable abbrev functionColimit (k : Type u) [CommRing k] (T : Type v)
    [TopologicalSpace T] : Type (max u v) :=
  Ring.DirectLimit (fun S : (DiscreteQuotient T)ᵒᵈ ↦ (pointType (OrderDual.ofDual S) → k))
    (fun _ _ h ↦ functionRingMap_ofLE k h)

namespace functionColimit

/-- The canonical map from the function ring on a discrete quotient into the colimit. -/
noncomputable abbrev of (k : Type u) [CommRing k] (T : Type v) [TopologicalSpace T]
    (S : DiscreteQuotient T) :
    (S → k) →+* functionColimit k T :=
  Ring.DirectLimit.of (fun S : (DiscreteQuotient T)ᵒᵈ ↦ (pointType (OrderDual.ofDual S) → k))
    (fun _ _ h ↦ functionRingMap_ofLE k h) (OrderDual.toDual S)

/-- A continuous map to a finite Hausdorff space induces a map from its function ring
into the function-ring colimit of the domain. -/
noncomputable def ofFinite (k : Type u) [CommRing k]
    {T : Type v} [TopologicalSpace T] {S : Type w}
    [TopologicalSpace S] [T2Space S] [_root_.Finite S] (p : C(T, S)) :
    (S → k) →+* functionColimit k T :=
  let pLC : LocallyConstant T S :=
    ⟨p, (IsLocallyConstant.iff_continuous p).mpr p.continuous⟩
  (of k T pLC.discreteQuotient).comp (functionRingMap pLC.lift)

end functionColimit

/-- The structure map from the coefficient ring to the function-ring colimit. -/
noncomputable def algebraMap_functionColimit (k : Type u) [CommRing k] (T : Type v)
    [TopologicalSpace T] :
    k →+* functionColimit k T :=
  (functionColimit.of k T ⊤).comp (Pi.constRingHom (⊤ : DiscreteQuotient T) k)

/-- The canonical algebra structure on the function-ring colimit. -/
noncomputable instance instAlgebra_functionColimit (k : Type u) [CommRing k]
    (T : Type v) [TopologicalSpace T] :
    Algebra k (functionColimit k T) :=
  RingHom.toAlgebra (algebraMap_functionColimit k T)

namespace functionColimit

end functionColimit

end RingHom.IndZariski

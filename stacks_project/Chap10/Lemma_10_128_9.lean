/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.EssentialFiniteness.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.TensorProduct.Basic
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
import StacksCheckRecall

/-!
@stack 05UV
-/

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

open IsLocalRing
open scoped TensorProduct Algebra.TensorProduct.Right

universe u v w x

section

variable {R : Type u} {S : Type v} {S' : Type w} {M : Type x}
variable [CommRing R] [CommRing S] [CommRing S']
variable [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
variable [IsLocalRing R] [IsLocalRing S] [IsLocalRing S']
variable [IsLocalHom (algebraMap R S)] [IsLocalHom (algebraMap S S')]
variable [AddCommGroup M] [Module S' M] [Module.FinitePresentation S' M]

local notation "ClosedFiber" => Ideal.Fiber (maximalIdeal R) S
local notation "ClosedFiberModule" => ClosedFiber ⊗[S] RestrictScalars S S' M

/- Domain-style sampling for Lemma 10.128.9:
* primary domain: local commutative algebra of essential finite presentation and fiberwise
  flatness along a local tower `R → S → S'`;
* sampled owner declarations:
  `Algebra.EssFiniteType`,
  `Algebra.EssFinitePresentation`,
  `Ideal.Fiber`,
  `RingHom.Flat.ClosedFiber.of_essFinitePresentation`,
  `Module.Flat.ClosedFiber.of_essFinitePresentation`;
* best owner abstraction: the new source-facing content is the upgrade
  `Algebra.EssFiniteType R S ⟶ Algebra.EssFinitePresentation R S` under fiberwise flatness
  hypotheses, while the closed fiber itself should live on the canonical owners
  `ClosedFiber = Ideal.Fiber (maximalIdeal R) S` and
  `ClosedFiberModule = ClosedFiber ⊗[S] RestrictScalars S S' M`.

Primitive data vs. derived API:
* primitive data: the local tower `R → S → S'`, the essential finite type hypothesis on `R → S`,
  the essential finite presentation hypothesis on `R → S'`, the finitely presented `S'`-module
  `M`, flatness of `ClosedFiberModule` over `ClosedFiber`, and flatness of `M` over `R` after
  restriction of scalars along `R → S'`;
* derived API: essential finite presentation of `R → S`, then the flatness conclusions from
  Lemma `10.128.8`.

Source/core/bridge triage:
* `source-facing`: the first theorem below, which is the extra Stacks content of Lemma `10.128.9`;
* `core/canonical`: `Algebra.EssFiniteType`, `Algebra.EssFinitePresentation`, `Ideal.Fiber`,
  `Module.Flat`, and `RingHom.Flat`;
* `bridge/view`: the quotient presentation
  `M ⧸ (Ideal.map (algebraMap R S) (maximalIdeal R) • (⊤ : Submodule S M))` of the canonical
  closed-fiber module after restricting scalars from `S'` to `S`.
-/

end

#check @Algebra.EssFiniteType
#check @Algebra.EssFinitePresentation
#check @Ideal.Fiber

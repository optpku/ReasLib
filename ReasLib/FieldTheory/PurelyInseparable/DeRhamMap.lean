/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.PurelyInseparable.HigherTrace
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Restrict

/-!
# De Rham forms and restriction of scalars for purely inseparable extensions

This module re-exports the de Rham wedge product through the higher-trace module for
extensions presented by `X ^ p - C a` in characteristic `p`. It also re-exports
restriction of scalars for modules, including the induced submodules and inclusions.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped TensorProduct
open CategoryTheory

universe u

namespace PurelyInseparableTrace.Higher

variable (p : ℕ) (hp : p.Prime)
variable (Λ R S : Type u) [CommRing Λ] [CommRing R] [CommRing S]
variable [Algebra (ZMod p) Λ] [Algebra (ZMod p) R] [Algebra Λ R]
variable [IsScalarTower (ZMod p) Λ R] [Nontrivial R]
variable [Algebra R S] [Algebra Λ S] [IsScalarTower Λ R S]
variable (a : R) (e : S ≃ₐ[R] AdjoinRoot (X ^ p - C a))

end PurelyInseparableTrace.Higher

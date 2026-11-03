/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalRing.ResidueField.Cotangent.JacobiZariski.Row
public import ReasLib.RingTheory.Smooth.Adic.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Adic formal smoothness and the residue-field Jacobi--Zariski row

@stack 0DYH

This leaf adds the topological hypothesis used to make the first nonzero arrow
of the residue-field Jacobi--Zariski row injective.  All algebraic maps and
exactness criteria remain in the lower leaves.
-/

@[expose] public section

open Algebra
open IsLocalRing

universe u v

namespace Algebra.H1Cotangent.ResidueField

section

variable {A : Type u} {B : Type v}
variable [CommRing A] [CommRing B] [Algebra A B]
variable [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)]
variable [IsNoetherianRing A] [IsNoetherianRing B]

end

section

variable {A B : Type u}
variable [CommRing A] [CommRing B] [Algebra A B]
variable [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)]
variable [IsNoetherianRing A] [IsNoetherianRing B]

end

end Algebra.H1Cotangent.ResidueField

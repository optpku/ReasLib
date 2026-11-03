/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.ChainComplex.Stability
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Concentration

/-!
# Stable Cotangent Modules of Algebra Presentations

@stack 00S5

This leaf packages the presentation-independent stable equivalence of
conormal modules.  The chain-complex stabilization is owned by
`ChainComplex.HomotopyEquiv`; this file only specializes it to canonical
maps between algebra presentations and, separately, to free
coordinates.
-/

@[expose] public section

open Algebra
open CategoryTheory

universe u v w

noncomputable section

namespace Algebra.Generators.Cotangent

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {ι ι' : Type w}

end Algebra.Generators.Cotangent

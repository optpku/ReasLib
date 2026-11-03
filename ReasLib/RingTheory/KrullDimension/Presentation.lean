/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Extension.Presentation.Basic
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.KrullDimension.Polynomial

@[expose] public section

/-!
# Krull Dimension Bounds from Finite Presentations

The statements in this leaf concern a chosen finite presentation over a
field.  They are independent of complete-intersection predicates and can be
reused whenever a presentation supplies generators and relations.

@stack 00ST
-/

universe u v w t

namespace MvPolynomial

variable {k : Type u} {ι : Type w} {σ : Type t} [Field k]

end MvPolynomial

namespace Algebra.Presentation

variable {k : Type u} {S : Type v} {ι : Type w} {σ : Type t}
variable [Field k] [CommRing S] [Algebra k S]

end Algebra.Presentation

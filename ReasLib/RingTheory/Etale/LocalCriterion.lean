/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.RingTheory.Unramified.LocalRing
public import ReasLib.RingTheory.LocalRing.ResidueField.Map
public import Mathlib.Tactic.CrossRefAttribute

/-!
# A local criterion for etaleness

This leaf packages the local flatness, residue-field separability, and
maximal-ideal criterion for an algebra to be etale at a selected prime.  The
selected prime determines its contraction, so the reusable statement does not
ask consumers to supply a duplicate `LiesOver` instance.
-/

@[expose] public section

universe u v

open IsLocalRing

namespace Algebra.IsEtaleAt

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable [Algebra.FinitePresentation R S]

end Algebra.IsEtaleAt

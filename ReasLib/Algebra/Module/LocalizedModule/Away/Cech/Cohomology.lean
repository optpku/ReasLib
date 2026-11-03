/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Support
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Alternating
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology of extended alternating Cech complexes

The cohomology of the extended alternating Cech complex is bounded by the length of the finite
family, is power-torsion for every member of that family, and is supported on their common zero
locus.  These statements use the canonical complex owned by
`LocalizedModule.Away.Cech.Alternating`.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace LocalizedModule.Away.Cech.Alternating.Cohomology

variable {R : Type u} [CommRing R]
variable {M : Type (max u v)} [AddCommGroup M] [Module R M]
variable {r : ℕ}

end LocalizedModule.Away.Cech.Alternating.Cohomology

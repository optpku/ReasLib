/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap10.Lemma_10_159_1.WellOrderedPrefix

@[expose] public section

universe u v w

open IsLocalRing

section

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- Helper for Lemma 10.159.1: the closed prefix field indexed by `β ≤ α`. This keeps the later
chain packaging from repeatedly re-elaborating the same proof-dependent field expression. -/
noncomputable def closedPrefixField
    (K : Type v) [Field K] [Algebra (ResidueField R) K]
    {α : Ordinal} (hα : α ≤ Ordinal.type (@WellOrderingRel K))
    (β : Set.Iic α) :
    IntermediateField (ResidueField R) K :=
  wellOrder_prefixField (R := R) (K := K) β.1 (le_trans β.2 hα)

/-- Helper for Lemma 10.159.1: the open prefix field indexed by `β < α`. This is the field
appearing in the limit-stage cover statement. -/
noncomputable def openPrefixField
    (K : Type v) [Field K] [Algebra (ResidueField R) K]
    {α : Ordinal} (hα : α ≤ Ordinal.type (@WellOrderingRel K))
    (β : Set.Iio α) :
    IntermediateField (ResidueField R) K :=
  wellOrder_prefixField (R := R) (K := K) β.1 (le_trans β.2.le hα)

end

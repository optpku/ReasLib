/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalRing.ResidueField.Section
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 15.116.10

Residue-map sections and their compatibility under local homomorphisms are owned by
`IsLocalRing.ResidueField.Section`.  This chapter file retains the two source clauses as tagged
checks and introduces no competing residue-field algebra instance.

@stack 09EZ
-/

#check @IsLocalRing.ResidueField.Section

#check @IsLocalRing.ResidueField.Section.Compatible


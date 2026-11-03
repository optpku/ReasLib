/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.HomologyAnnihilator
public import ReasLib.RingTheory.Sequence.Koszul.Family
public import ReasLib.RingTheory.Sequence.Koszul.Homotopy
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite-family Koszul contraction API

This file owns the finite-family specialization of the linear-form contraction.  The generic
homological annihilator statements live with homology maps, while this namespace supplies the
canonical basis-vector specialization used for a family of ring elements.

@stack 0663
-/

@[expose] public section

noncomputable section

open CategoryTheory
open HomologicalComplex

universe u

variable {R : Type u} [CommRing R]

namespace KoszulComplex.Family

end KoszulComplex.Family

end

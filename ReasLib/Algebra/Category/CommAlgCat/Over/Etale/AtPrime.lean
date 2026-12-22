/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommAlgCat.Over.Target
public import ReasLib.RingTheory.LocalRing.ResidueField.Map
public import ReasLib.RingTheory.LocalRing.ResidueField.MaximalIdeal
public import ReasLib.Algebra.Category.CommAlgCat.Over.Etale
public import ReasLib.RingTheory.RingHom.IndEtale.Basic
public import ReasLib.RingTheory.Etale.Essential
public import ReasLib.Algebra.Category.CommAlgCat.Over.Etale.Neighborhood
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Pointed etale geometry at a prime

This leaf specializes the general category of pointed etale algebras to the
canonical residue-field target `κ(p)`. It owns only the prime-indexed views:
the category, its source diagram, its prime-localized diagram, and the bridge
to `PrimeSpectrum.EtaleNeighborhood`. General filteredness is supplied by
`CommAlgCat.Over.Etale.instIsFiltered`, so no prime-specific wrapper is needed.

@stack 04GV
-/

open CategoryTheory

universe u

namespace CommAlgCat.Over.Etale.AtPrime

variable {R : Type u} [CommRing R]

/-- The spectrum point represented by a prime ideal. -/
@[stacks 04GV "prime point for the pointed etale category"]
def point (p : Ideal R) [p.IsPrime] : PrimeSpectrum R :=
  ⟨p, inferInstance⟩

/-- The category of etale `R`-algebras pointed at the residue field of `p`. -/
@[stacks 04GV "prime-indexed pointed etale category"]
abbrev category (p : Ideal R) [p.IsPrime] :=
  CommAlgCat.Over.Etale.category R p.ResidueField

/-- The source diagram of pointed etale `R`-algebras at `p`. -/
@[stacks 04GV "source diagram of prime-indexed pointed etale algebras"]
noncomputable abbrev sourceDiagram (p : Ideal R) [p.IsPrime] :
    category p ⥤ CommAlgCat R :=
  CommAlgCat.Over.Etale.diagram R p.ResidueField

end CommAlgCat.Over.Etale.AtPrime

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.CommAlgCat.Over.Etale.AtPrime
public import ReasLib.Algebra.Category.CommAlgCat.Over.Etale.Localization
public import ReasLib.Algebra.Category.CommAlgCat.Over.Etale.Neighborhood
public import ReasLib.Algebra.Category.CommAlgCat.Over.Target.Localization
public import ReasLib.RingTheory.Henselian.Henselization
public import ReasLib.RingTheory.RingHom.IndEtale.Henselian.ResiduePoint

@[expose] public section

/-!
# Pointed-etale presentations of henselizations

This leaf is the neutral presentation interface for a henselization of the
prime localization `Rₚ`. Its objects are the canonical pointed-etale
`R`-algebras over `κ(p)`, and its localized diagram is inherited directly from
`CommAlgCat.Over.Etale.Localization`. The geometric `EtaleNeighborhood`
representation is exposed only as a bridge; it is not a second category owner.

The presentation stores chosen lifts explicitly. Consequently a public
definition never manufactures a non-`Prop` map with `Classical.choose`, while
the colimit assertions remain proposition-valued `Nonempty` statements.

@stack 04GV
-/

open CategoryTheory
open CategoryTheory.Limits
open IsLocalRing

universe u

noncomputable section

namespace IsHenselizationOf.PointedEtale

section Base

variable {R : Type u} [CommRing R]

/-! ### Canonical pointed-etale base -/

/- The prime-indexed category and its two diagrams are owned by the neutral
`CommAlgCat.Over.Etale.AtPrime` leaf.  These source-facing abbreviations retain
the historical namespace without creating a second implementation. -/

/-- Source-facing name for the canonical spectrum point at `p`. -/
@[stacks 04GV "prime point underlying a pointed-etale presentation"]
abbrev basePoint (p : Ideal R) [p.IsPrime] : PrimeSpectrum R :=
  CommAlgCat.Over.Etale.AtPrime.point p

/-- Source-facing name for the prime-indexed pointed-etale category. -/
@[stacks 04GV "canonical pointed-etale category at a prime"]
abbrev category (p : Ideal R) [p.IsPrime] :=
  CommAlgCat.Over.Etale.AtPrime.category p

/-- Source-facing name for the prime-indexed source diagram. -/
@[stacks 04GV "source pointed-etale diagram at a prime"]
noncomputable abbrev sourceDiagram (p : Ideal R) [p.IsPrime] :
    category p ⥤ CommAlgCat R :=
  CommAlgCat.Over.Etale.AtPrime.sourceDiagram p

end Base

section Target

variable {R : Type u} [CommRing R]
variable {p : Ideal R} [p.IsPrime]
variable {Rh : Type u} [CommRing Rh]
variable [Algebra (Localization.AtPrime p) Rh]
variable [IsHenselizationOf (Localization.AtPrime p) Rh]

/-! ### A chosen henselization target -/

/-- Restrict the scalar structure of a chosen `Rₚ`-algebra to `R`. This is a
named owner because installing it globally would compete with other `R`
algebra structures on the same target. -/
@[stacks 04GV "source scalar structure of a henselization target"]
noncomputable abbrev sourceAlgebra : Algebra R Rh :=
  Algebra.restrictScalars R (Localization.AtPrime p) Rh

/-- The chosen henselization as an object of `CommAlgCat` over `Rₚ`. -/
@[stacks 04GV "localized henselization target object"]
noncomputable abbrev localizedTarget : CommAlgCat (Localization.AtPrime p) :=
  CommAlgCat.of (Localization.AtPrime p) Rh

/-- The same chosen target viewed as an `R`-algebra by restriction of scalars. -/
@[stacks 04GV "source henselization target object"]
noncomputable def sourceTarget : CommAlgCat R :=
  -- Pin the named restriction-of-scalars owner only while materializing the
  -- categorical target; it is deliberately not registered globally.
  letI : Algebra R Rh := sourceAlgebra (p := p)
  CommAlgCat.of R Rh

namespace Lift

end Lift

/-! ### Presentation and cocones -/

namespace Presentation

end Presentation

end Target

end IsHenselizationOf.PointedEtale

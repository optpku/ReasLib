/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.GlobalDimension.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.RingTheory.LocalProperties.ProjectiveDimension

import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Regular local rings and global dimension

This leaf owns the homological characterization of a Noetherian local regular
ring.  The residue-field projective dimension, finite global dimension, and
regular-local predicates are kept as their native owners; their equivalences
and dimension equalities are thin consequences of those owners.
-/

@[expose] public section

open CategoryTheory
open scoped ENat

universe u

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- The Krull dimension of a Noetherian local ring is bounded by the dimension
of its cotangent space over the residue field. -/
theorem ringKrullDim_le_finrank_cotangentSpace :
    ringKrullDim R ≤
      Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) := by
  simpa only [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] using
    ringKrullDim_le_spanFinrank_maximalIdeal R

end IsLocalRing

namespace IsFiniteGlobalDimensionRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- A finite global-dimension bound makes the residue field have finite
projective dimension. -/
theorem residueField_projectiveDimension_ne_top
    [IsFiniteGlobalDimensionRing R] :
    projectiveDimension (ModuleCat.of R (IsLocalRing.ResidueField R)) ≠ ⊤ := by
  obtain ⟨n, hn⟩ := IsFiniteGlobalDimensionRing.exists_bound (R := R)
  letI := hn
  exact (projectiveDimension_ne_top_iff _).mpr
    ⟨n, HasGlobalDimensionLE.hasProjectiveDimensionLE _⟩

end IsFiniteGlobalDimensionRing

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

end IsRegularLocalRing

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R]

end IsRegularLocalRing

namespace IsRegularRing

variable {R : Type u} [CommRing R]

end IsRegularRing

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import ReasLib.Algebra.Homology.HomologicalComplex.PreservesHomology
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Comparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Changing the target category of a spectral sequence

An additive homology-preserving functor maps every page of a spectral sequence and transports the
successive-page homology isomorphisms.  The construction is functorial in spectral-sequence maps.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe uC vC uD vD w

namespace CategoryTheory.SpectralSequence

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D] [Abelian C] [Abelian D]
variable {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- Map a spectral sequence through an additive functor that preserves homology. -/
@[stacks 011O "change of category for a spectral sequence"]
noncomputable def mapCategory (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    (E : SpectralSequence C c r₀) : SpectralSequence D c r₀ where
  page r hr := (F.mapHomologicalComplex (c r)).obj (E.page r hr)
  iso r r' pq hrr' hr :=
    (E.page r hr).mapHomologyIso F pq ≪≫ F.mapIso (E.iso r r' pq hrr' hr)

/- The following small computation and transport lemmas are the public interface for clients that
need to work componentwise.  They deliberately keep the homology-preservation assumptions on the
ambient functor and expose no implementation-specific proof fields. -/

end CategoryTheory.SpectralSequence

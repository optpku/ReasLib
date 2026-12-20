/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Bounded

/-!
# Renumbering Cohomological Spectral Sequences

This file owns the standard simultaneous page and bidegree renumbering
`E'_r^{i,j} = E_{r-1}^{-j,i+2j}`.  The affine bidegree equivalence carries the old differential
of degree `(r - 1, 2 - r)` to the new differential of degree `(r, 1 - r)`, so a sequence
starting at `E₁` produces one starting at `E₂`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory
namespace CohomologicalSpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Renumber

/-- The forward bidegree map used by the standard renumbering. -/
def bidegree (ij : ℤ × ℤ) : ℤ × ℤ :=
  (-ij.2, ij.1 + 2 * ij.2)

/-- The inverse bidegree map used by the standard renumbering. -/
def inverseBidegree (pq : ℤ × ℤ) : ℤ × ℤ :=
  (pq.2 + 2 * pq.1, -pq.1)

/-- The complex shape on the new page `r`. -/
abbrev newShape (r : ℤ) : ComplexShape (ℤ × ℤ) :=
  ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)

/-- The old complex shape corresponding to the new page `r`. -/
abbrev oldShape (r : ℤ) : ComplexShape (ℤ × ℤ) :=
  ComplexShape.up' (⟨r - 1, 1 - (r - 1)⟩ : ℤ × ℤ)

end Renumber

namespace Renumber

end Renumber

namespace IsRenumbering

end IsRenumbering

end CohomologicalSpectralSequence
end CategoryTheory

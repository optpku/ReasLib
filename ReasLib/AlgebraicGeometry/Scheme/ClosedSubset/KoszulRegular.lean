/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import ReasLib.RingTheory.Sequence.Koszul.Regularity

/-!
# Affine schemes and Koszul regularity

This module re-exports the affine scheme API together with the theory of regular
sequences and their Koszul complexes. Koszul regularity is expressed by vanishing
of positive Koszul homology, with versions for sequences acting on a module and
for sequences in the ring itself.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ClosedSubset

end AlgebraicGeometry.ClosedSubset

end

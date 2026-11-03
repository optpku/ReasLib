/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.HopkinsLevitzki
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Module
public import ReasLib.RingTheory.Ideal.HilbertSamuel.Finiteness
public import ReasLib.RingTheory.Polynomial.Numerical
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hilbert Function of an Associated Graded Module

The homogeneous pieces of `gr_I(M)` are modules over `R ⧸ I`.  This file
owns their finiteness, length comparison, and the generalized Hilbert
polynomial statement; no local-ring hypothesis is built into the core API.
-/

@[expose] public section

noncomputable section

universe u v

open Filter

namespace Ideal.AssociatedGraded

variable {R : Type u} [CommRing R]

end Ideal.AssociatedGraded

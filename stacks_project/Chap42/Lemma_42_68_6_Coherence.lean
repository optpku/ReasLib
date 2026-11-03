/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.FiniteLength.Determinant.Exact.Naturality
public import ReasLib.Algebra.Module.FiniteLength.Determinant.Exact.ThreeByThree
public import ReasLib.Algebra.Module.FiniteLength.Determinant.Exact.ExteriorPower

/-!
# Coherence of finite-length determinant lines

Compatibility bridge for exact-sequence naturality, signed three-by-three coherence, and the
residue-vector-space comparison.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v

namespace Module.FiniteLengthDeterminant

variable {R : Type u} [CommRing R] [IsLocalRing R]

/- Naturality of the exact-sequence determinant equivalence has the expected type. -/

/- Signed three-by-three coherence has the expected type. -/

/- Compatibility with the top exterior power has the expected type. -/

end Module.FiniteLengthDeterminant

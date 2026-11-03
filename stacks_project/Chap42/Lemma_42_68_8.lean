/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.Algebra.Module.FiniteLength.Determinant.Restriction

open CategoryTheory
open scoped TensorProduct

universe u u' v

variable {R' : Type u'} {R : Type u} [CommRing R'] [CommRing R]
variable [IsLocalRing R'] [IsLocalRing R]

/- Lemma 42.68.8 (1): restriction of scalars preserves finite length when the local
homomorphism induces an equivalence of residue fields. -/
@[stacks 02PC] #check
  (Module.FiniteLengthDeterminant.Restriction.isFiniteLength :
    ∀ (f : R' →+* R) [IsLocalHom f]
      (hκ : Function.Bijective (IsLocalRing.ResidueField.map f))
      (M : ModuleCat.{v} R) (hM : IsFiniteLength R M),
      IsFiniteLength R' ((ModuleCat.restrictScalars f).obj M))

/- Lemma 42.68.8 (2): restriction of scalars canonically identifies the determinant lines,
semilinearly over the induced residue-field equivalence. -/

/- Lemma 42.68.8 (3): the canonical determinant-line equivalence is natural in module
isomorphisms. -/

/- Lemma 42.68.8 (4): the canonical determinant-line equivalence is compatible with the
short-exact determinant equivalences. -/


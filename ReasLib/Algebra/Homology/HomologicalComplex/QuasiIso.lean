/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Homology/QuasiIso.lean
-/

module

public import Mathlib.Algebra.Homology.QuasiIso
public import ReasLib.Algebra.Homology.HomologicalComplex.QuasiIso.MonoEpi
import ReasLib.Tactic.StacksAttribute

/-! # Quasi-isomorphisms and degreewise homology maps -/

@[expose] public section

open CategoryTheory Limits HomologicalComplex

variable {C ι : Type*} [Category* C] [HasZeroMorphisms C] {c : ComplexShape ι}
  {K L : HomologicalComplex C c}

add_to_stacks 010Z "(1), the definition" QuasiIso

add_to_stacks 0115 "(1), the definition; `QuasiIso` is stated for an arbitrary `ComplexShape`, so
the chain- and cochain-complex tags are the same declaration."
  QuasiIso

/-- **Stacks 010Z (1) and 0115 (1).** A morphism of complexes is a quasi-isomorphism exactly when
the induced map `Hᵢ(f) : Hᵢ(K) ⟶ Hᵢ(L)` is an isomorphism for every `i`. -/
@[stacks 010Z "(1), identified with the Stacks wording",
  stacks 0115 "(1), identified with the Stacks wording", sga "4½ Etat_0 3.1.7"]
lemma HomologicalComplex.quasiIso_iff_isIso_homologyMap (f : K ⟶ L)
    [∀ i, K.HasHomology i] [∀ i, L.HasHomology i] :
    QuasiIso f ↔ ∀ i, IsIso (homologyMap f i) :=
  (quasiIso_iff f).trans (forall_congr' fun i ↦ quasiIsoAt_iff_isIso_homologyMap f i)

add_to_stacks 0110 "part 2" HomotopyEquiv.quasiIso_hom

add_to_stacks 0116 "part 2" HomotopyEquiv.quasiIso_hom

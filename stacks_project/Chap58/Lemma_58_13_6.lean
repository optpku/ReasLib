/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.FieldTheory.Galois.IntegralClosure.ResidueGalois
import ReasLib.FieldTheory.Galois.IntegralClosure.SeparableTame

@[expose] public section

open scoped Pointwise
open Ideal IsLocalRing

universe u v w

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K]
variable (Ksep : Type w) [Field Ksep] [Algebra A Ksep] [Algebra K Ksep]
  [IsScalarTower A K Ksep] [IsSepClosure K Ksep]

/- Lemma 58.13.6 (1): the branch residue field is an algebraic closure of the base residue field. -/

/- Lemma 58.13.6 (2): the decomposition-group residue action has inertia as kernel. -/

/- Lemma 58.13.6 (3): the decomposition group surjects onto the residue Galois group. -/

variable (m : Ideal (integralClosure A Ksep)) [m.IsMaximal]

/- Lemma 58.13.6 (4): the wild-to-inertia-to-tame sequence is exact. -/

/- Lemma 58.13.6 (5): wild inertia is normal in the decomposition group. -/

/- Lemma 58.13.6 (6): wild inertia is trivial in residue characteristic zero. -/

/- Lemma 58.13.6 (7): wild inertia is a pro-p group in positive residue characteristic. -/

/- Lemma 58.13.6 (8): the canonical full tame character is surjective. -/

/- Lemma 58.13.6 (9): the full tame character has wild inertia as kernel. -/

/- Lemma 58.13.6 (10): the tame character is equivariant under decomposition-group conjugation. -/

/- Lemma 58.13.6 (11): the tame quotient is isomorphic to the full roots-of-unity limit. -/


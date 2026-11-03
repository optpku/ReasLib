/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.FinitePresentation.Relative.Exact
import StacksCheckRecall

/-!
Lemma 15.81.9 (0671): relative finite presentation in a short exact sequence.

@stack 0671
-/

@[expose] public section

universe u v w x y

variable {R : Type u} {A : Type v}
variable {M' : Type w} {M : Type x} {M'' : Type y}
variable [CommRing R] [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
variable [AddCommGroup M'] [Module A M']
variable [AddCommGroup M] [Module A M]
variable [AddCommGroup M''] [Module A M'']

/- Lemma 15.81.9 (0671) (1): relative finite presentation is closed under extensions. -/

/- Lemma 15.81.9 (0671) (2): a finite kernel source and relatively finitely presented middle
term give a relatively finitely presented quotient. -/


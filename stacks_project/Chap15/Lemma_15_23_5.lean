/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Reflexive
import StacksCheckRecall

/-!
# Lemma 15.23.5

This file recalls the exact-sequence closure property of finite reflexive modules.

@stack 0EB8
-/

@[expose] public section

open Module

universe u v w x

/- Lemma 15.23.5: in an exact sequence of finite modules over a Noetherian domain, a reflexive
middle term and torsion-free target force the source to be reflexive. -/

/- The reusable form requiring only a finite middle term and a torsion-free represented quotient. -/


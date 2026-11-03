/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc.Coequalizer
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

/- Lemma 35.13.8: a morphism coequalized by two scheme morphisms is their coequalizer
when its base change is their coequalizer on every member of an fpqc covering family and
on every pairwise overlap. -/


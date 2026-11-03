/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Over.StalkGluing.Neighborhood
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 32.20.4 (1): if the open and stalk components corresponding to a finitely presented
object over `U'` are separated, then after shrinking `U'` around `s` while retaining `U`, its
restriction is separated. -/

/- Lemma 32.20.4 (2): if the open and stalk components corresponding to a finitely presented
object over `U'` are proper, then after shrinking `U'` around `s` while retaining `U`, its
restriction is proper. -/

/- Lemma 32.20.4 (3): if the open and stalk components corresponding to a finitely presented
object over `U'` are finite, then after shrinking `U'` around `s` while retaining `U`, its
restriction is finite. -/

/- Lemma 32.20.4 (4): if the open and stalk components corresponding to a finitely presented
object over `U'` are étale, then after shrinking `U'` around `s` while retaining `U`, its
restriction is étale. -/

/- Lemma 32.20.4 (5): if the open and stalk components corresponding to a morphism of
finite-presentation objects over `U'` are separated, then after shrinking `U'` around `s` while
retaining `U`, its restriction is separated. -/

/- Lemma 32.20.4 (6): if the open and stalk components corresponding to a morphism of
finite-presentation objects over `U'` are proper, then after shrinking `U'` around `s` while
retaining `U`, its restriction is proper. -/

/- Lemma 32.20.4 (7): if the open and stalk components corresponding to a morphism of
finite-presentation objects over `U'` are finite, then after shrinking `U'` around `s` while
retaining `U`, its restriction is finite. -/

/- Lemma 32.20.4 (8): if the open and stalk components corresponding to a morphism of
finite-presentation objects over `U'` are étale, then after shrinking `U'` around `s` while
retaining `U`, its restriction is étale. -/


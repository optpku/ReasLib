/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import stacks_project.Chap49.Lemma_49_10_1
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.QuasiFinite
import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Local
import ReasLib.RingTheory.Extension.Cotangent.Determinant
import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u v

/- Remark 49.13.1 (1): a locally quasi-finite syntomic morphism admits affine
neighborhoods with a square relative-global-complete-intersection presentation. -/

/- Remark 49.13.1 (2): on an affine square complete-intersection chart, the naive
cotangent complex is the two-term presentation complex from the conormal module
to the free module on the coordinate differentials. -/
@[stacks 0FKC] #check (Algebra.Extension.NaiveCotangent.complex :
  ∀ {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S],
    Algebra.Extension R S → ChainComplex (ModuleCat S) ℕ)

/- Remark 49.13.1 (3): the classes of the displayed relations form a basis of
the presentation conormal module. -/

/- Remark 49.13.1 (4): the local coordinate determinant line is free on the
ratio of the coordinate-differential wedge and the relation-class wedge. -/

/- Remark 49.13.1 (5): in those coordinates, the canonical section is the
Jacobian determinant times the displayed generator. -/


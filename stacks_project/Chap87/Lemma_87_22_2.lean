/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Taut
import StacksCheckRecall

/-!
# Taut charts and representability by algebraic spaces

Lemma 87.22.2 records that a morphism of locally countably indexed formal
algebraic spaces is representable by algebraic spaces if and only if its
étale affine charts, or some Definition 87.11.1 covering of the target or of
the source, correspond to taut maps of `WAdm^count`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ChosenBigFppfSite TopologicalRing

universe u v

open AlgebraicGeometry.IsLocallyCountablyIndexed

/- Lemma 87.22.2: Taut affine étale-chart testing, taut target-cover testing,
taut source-cover testing, and representability by algebraic spaces are
equivalent for morphisms of locally countably indexed formal algebraic spaces. -/


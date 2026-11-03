/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap67.Definition_67_20_2_Affine
public import stacks_project.Chap67.Definition_67_48_3_RelativeSpectrum
public import stacks_project.Chap67.Lemma_67_20_7_AffineOver

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Over

/-!
# Affine relative spectrum of a quasi-coherent algebra

The historical imports and typed checks expose the shared affine relative-spectrum
API to downstream consumers.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u


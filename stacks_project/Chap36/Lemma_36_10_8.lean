/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InternalHom.AffineCohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InternalHom.Finiteness
public import stacks_project.Chap36.«36_3_5_1_DerivedQCoh»
public import stacks_project.Chap36.Lemma_36_10_1_PseudoCoherent
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.DerivedCategory.InternalHom
open CategoryTheory.MonoidalClosed
open Functor.PullbackInternalHom.Left
open DerivedCategory.TStructure
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.ModuleDerived
open Opposite TopologicalSpace

noncomputable section

universe u

/- Lemma 36.10.8 (1): derived internal Hom from a pseudo-coherent complex to a
bounded-below complex with quasi-coherent cohomology again has quasi-coherent cohomology. -/

/- Clause (2): the same derived internal Hom is locally bounded below. -/

/- Clause (3): a perfect source preserves quasi-coherent cohomology without a boundedness
assumption on the target. -/

/- Clause (4): on an affine scheme, the tilde/internal-Hom comparison is invertible for a
pseudo-coherent source and bounded-below target. -/

/- Clause (5): on an affine scheme, the tilde/internal-Hom comparison is invertible for a
perfect source and arbitrary target. -/

/- Clause (6): affine internal-Hom cohomology is the sheafification of the presheaf of
localized Ext groups on principal opens. -/


/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.RegularImmersion
public import stacks_project.Chap42.Lemma_42_55_3_NormalClass
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.BivariantClass
open AlgebraicGeometry.Scheme.Hom AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle

noncomputable section

universe u

/- Lemma 42.59.1: regular immersions have regular composite, and the completed Gysin
class of the composite is the convolution of their completed Gysin classes. -/

/- The composite of two regular immersions is a regular immersion. -/


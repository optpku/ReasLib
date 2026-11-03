/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.BaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.RelativeProj
open SheafOfModules.RingedSite

noncomputable section

universe u

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/- Definition 71.11.3

Let `S` be a scheme. Let `X` be an algebraic space over `S`. Let `𝒜` be a
quasi-coherent sheaf of graded `𝒪_X`-algebras. The relative homogeneous spectrum of
`𝒜` over `X`, or the homogeneous spectrum of `𝒜` over `X`, or the relative Proj of
`𝒜` over `X` is the algebraic space `F` over `X` of Lemma 71.11.2. We denote it
`π : underline{Proj}_X(𝒜) ⟶ X`. -/


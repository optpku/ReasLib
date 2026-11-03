/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.H.Descent
import StacksCheckRecall

/-!
# Lemma 38.35.3

Finite affine h-covering families, their refinements, and equality of
refinements descend along directed inverse limits of affine schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

/- Lemma 38.35.3 (1): a standard h covering of an affine directed limit
descends to a standard h covering at one of the affine stages. -/

/- Lemma 38.35.3 (2): a refinement between the limit pullbacks of two
standard h coverings descends after passing to a later stage. -/

/- Lemma 38.35.3 (3): equality of refinements after pullback to the limit is
detected after pullback to some later affine stage. -/


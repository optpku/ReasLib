/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Proper.Locality
import StacksCheckRecall

/-!
# Characterizations of proper morphisms of formal algebraic spaces

Lemma 87.31.2 records that a morphism of formal algebraic spaces is proper iff
this is tested by proper projections after scheme-valued and affine base
change, by algebraic-space properness of affine-scheme-valued fibre products,
and by a Definition 87.11.1 étale atlas of the target.
-/

open CategoryTheory AlgebraicGeometry

universe u

/- Lemma 87.31.2: properness of a morphism of formal algebraic spaces is
equivalent to the five scheme, affine, algebraic-space, and atlas conditions. -/


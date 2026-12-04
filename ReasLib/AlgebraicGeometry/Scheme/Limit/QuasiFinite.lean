/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.MorphismBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite

/-!
# Inverse-limit tools for quasi-finite morphisms

This module re-exports base change of a morphism to the stages and limit of a
directed inverse system with affine transition maps. It also collects the
theory of quasi-finite scheme morphisms, including the pointwise criterion
combining finite type and quasi-finiteness on stalks.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Limit.QcqsMorphismBaseChange

end AlgebraicGeometry.Scheme.Limit.QcqsMorphismBaseChange

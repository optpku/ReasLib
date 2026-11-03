/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.BeauvilleLaszlo.GlueableFunctor

/-!
# Glueable algebraic spaces for a Beauville–Laszlo pair

This source-facing module records the public types of the reusable glueable
algebraic-space API.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.BeauvilleLaszloGlueing

/- The object property of glueable algebraic spaces over `Spec R`. -/

/- Its defining affine étale test condition. -/

/- The canonical affine-cover characterization, owned by the algebraic-space API. -/

/- The restriction of the canonical Beauville–Laszlo functor. -/

/- Its defining composition equation. -/

/- Faithfulness of the restricted functor for a glueing pair. -/

/- Injectivity on morphisms of glueable algebraic spaces. -/

end AlgebraicGeometry.AlgebraicSpace.BeauvilleLaszloGlueing

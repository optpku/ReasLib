/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocallyOfType
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 29.14.4 (1): a morphism is locally of type `P` exactly when every map on sections
induced by compatible affine opens has property `P`. -/

/- Lemma 29.14.4 (2): a morphism is locally of type `P` exactly when the target has an open
cover whose pullbacks have open covers by morphisms locally of type `P`. -/

/- Lemma 29.14.4 (3): a morphism is locally of type `P` exactly when the target has an affine
open cover whose pullbacks have affine open covers with all induced maps on global sections
satisfying `P`. -/

/- Lemma 29.14.4 (4): restricting a morphism locally of type `P` to compatible open
subschemes preserves the property of being locally of type `P`. -/


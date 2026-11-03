/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.EulerCharacteristic.Components

open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u v

/- Lemma 33.45.2: for a coherent module on a scheme proper over a field, subtracting the
stalk-length-weighted Euler characteristics of the twists on all maximal-dimensional support
components from the Euler characteristic of each twist gives a rational multivariable polynomial
which is zero or has total degree strictly below the dimension of the support. -/


/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Optimization.Proximal.Scalar.AbsoluteValue
public import ReasLib.Optimization.Proximal.Scalar.Cubic
public import ReasLib.Optimization.Proximal.Scalar.Linear
public import ReasLib.Optimization.Proximal.Scalar.LogBarrier

/-!
# Scalar proximal mappings

This module exports scalar proximal formulas for the absolute-value penalty, the
nonnegative cubic penalty, constrained linear penalties, and the logarithmic barrier.
The formulas include soft thresholding for absolute value and a positive quadratic
root for the scaled logarithmic barrier.
-/

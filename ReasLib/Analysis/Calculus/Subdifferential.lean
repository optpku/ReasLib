/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.EReal
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Basic
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Convex
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Defs
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Smooth
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.InnerProduct.Basic
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.InnerProduct.ClosedGraph
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.InnerProduct.Smooth
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.EReal
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.Basic
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.Convex
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.FiniteDimensional
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.Representation
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.WeakStar

/-!
# Fréchet and limiting subdifferentials

This module collects Fréchet and limiting subdifferentials for real- and
extended-real-valued functions. It exports strong and weak-star limiting
versions in the continuous dual and vector representations in inner-product
spaces. The exports also cover convex and smooth functions, finite-dimensional
comparisons, and closed graph results.
-/

/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module
public import ReasLib.Analysis.Calculus.NormalCone
public import ReasLib.Analysis.Normed.Convergence
public import ReasLib.Analysis.Convex.Subdifferential.Within.Real

public import ReasLib.Topology.MetricSpace.Continuity
public import ReasLib.Analysis.Calculus.FDeriv.Estimates
public import ReasLib.Analysis.Calculus.Gradient.Estimates
public import ReasLib.Analysis.Calculus.Gradient.Quadratic
public import ReasLib.Analysis.Calculus.Gradient.ContDiff
public import ReasLib.Analysis.Calculus.Gradient.MeanValue

public import ReasLib.Analysis.Calculus.Gradient.Mul
public import ReasLib.Analysis.Calculus.Gradient.Comp

public import ReasLib.Analysis.Calculus.Gradient.Add
public import ReasLib.Analysis.Calculus.Gradient.SMul

-- Imports are registered by the verified integration pipeline.

public import ReasLib.Analysis.Convex.FirstOrder
public import ReasLib.Analysis.Convex.Optimality
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.InnerProductSpace.Cocoercive
public import ReasLib.Analysis.InnerProductSpace.QuadraticUpperModel
public import ReasLib.Analysis.Convex.QuadraticUpperModel
public import ReasLib.Analysis.Calculus.LSmooth.Cocoercive
public import ReasLib.Optimization.Algorithms.GradientDescent.GradientDescent
public import ReasLib.Analysis.Convex.StrongConvex
public import ReasLib.Optimization.Algorithms.GradientDescent.GradientDescentStrongConvex
public import ReasLib.Analysis.Calculus.LSmooth.StrongConvex
public import ReasLib.Analysis.Convex.Subdifferential.Within.Existence
public import ReasLib.Analysis.Convex.Subdifferential.Within.InnerProduct
public import ReasLib.Analysis.Convex.Subdifferential.Within.Basic
public import ReasLib.Analysis.Convex.Subdifferential.Within.InnerProductExistence
public import ReasLib.Analysis.Convex.Subdifferential.Within.Calculus
public import ReasLib.Analysis.Convex.Subdifferential.Within.Basic
public import ReasLib.Analysis.Convex.Subdifferential.SupportContinuous
public import ReasLib.Analysis.Convex.Continuous
public import ReasLib.Analysis.Convex.Subdifferential.ContinuousSum
public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct.Abs
public import ReasLib.Topology.Semicontinuity.CompactMinimizers
public import ReasLib.Optimization.Proximal.Real.Basic
public import ReasLib.Optimization.Proximal.Real.Existence
public import ReasLib.Optimization.Proximal.Real.Optimality
public import ReasLib.Analysis.Convex.StrictQuasiconvex
public import ReasLib.Optimization.Algorithms.ProximalGradient.ProximalGradient
public import ReasLib.Optimization.Algorithms.ProximalGradient.NesterovSmooth
public import ReasLib.Algebra.Order.WeightedPotential
public import ReasLib.Optimization.Algorithms.ProximalGradient.AcceleratedProximalGradient
public import ReasLib.Optimization.Algorithms.ProximalGradient.AveragedProximalGradient
public import ReasLib.Optimization.Duality.AugmentedLagrangian
public import ReasLib.Analysis.Calculus.LeastSquares
public import ReasLib.Analysis.Convex.Subdifferential.Lipschitz
public import ReasLib.Optimization.Algorithms.Subgradient.SubgradientMethod
public import ReasLib.Optimization.Algorithms.Subgradient.SubgradientMethodConvergence
public import ReasLib.Geometry.Convex.Cone.Caratheodory
public import ReasLib.Geometry.Convex.Cone.Closed
public import ReasLib.Analysis.Convex.FarkasMixed
public import ReasLib.Analysis.Convex.Subdifferential.Within.ClosedGraph
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Defs
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Basic
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.InnerProduct.Basic
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Convex
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Smooth
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.Smooth
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.InnerProduct.Smooth
public import ReasLib.Optimization.Proximal.Nonconvex

public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.InnerProduct.ClosedGraph
public import ReasLib.Analysis.KurdykaLojasiewicz.Desingularizer

public import ReasLib.Analysis.KurdykaLojasiewicz.Basic
public import ReasLib.Analysis.KurdykaLojasiewicz.Noncritical

public import ReasLib.Analysis.KurdykaLojasiewicz.Uniform
public import ReasLib.Analysis.KurdykaLojasiewicz.Convergence
public import ReasLib.Analysis.KurdykaLojasiewicz.Quadratic

public import ReasLib.Analysis.Convex.SignedCombination

public import ReasLib.Optimization

public import ReasLib.Analysis.Matrix

public import ReasLib.LinearAlgebra.Matrix

public import ReasLib.Geometry.Convex.Matrix

public import ReasLib.Analysis.Calculus.Subdifferential
public import ReasLib.Analysis.Convex.Subdifferential.All

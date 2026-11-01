/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import ReasLib.MergeRecovery.PrivateAccess
public import ReasLib.Optimization.Algorithms.ADMM.Convergence
public import ReasLib.Optimization.Algorithms.ADMM.Convex
public import ReasLib.Optimization.Algorithms.ADMM.Descent
public import ReasLib.Optimization.Algorithms.BCD.Convergence
public import ReasLib.Optimization.Algorithms.Feasibility.DualProjectedSubgradientLP
public import ReasLib.Optimization.Algorithms.Feasibility.EuclideanGreedyLinearFeasibility
public import ReasLib.Optimization.Algorithms.Feasibility.GreedyLinearFeasibility
public import ReasLib.Optimization.Algorithms.Feasibility.GreedyProjection
public import ReasLib.Optimization.Algorithms.Feasibility.GreedyProjectionConvergence
public import ReasLib.Optimization.Algorithms.Feasibility.NonnegativeAffineFeasibility
public import ReasLib.Optimization.Algorithms.Feasibility.PartialAveraging
public import ReasLib.Optimization.Algorithms.GradientDescent.Convergence
public import ReasLib.Optimization.Algorithms.GradientDescent.GradientDescent
public import ReasLib.Optimization.Algorithms.GradientDescent.GradientDescentStrongConvex
public import ReasLib.Optimization.Algorithms.GradientDescent.GradientMethod
public import ReasLib.Optimization.Algorithms.MirrorDescent.Convergence
public import ReasLib.Optimization.Algorithms.MirrorDescent.MirrorDescent
public import ReasLib.Optimization.Algorithms.MirrorDescent.MirrorDescentStepsize
public import ReasLib.Optimization.Algorithms.MirrorDescent.NonEuclideanConvergence
public import ReasLib.Optimization.Algorithms.MirrorDescent.NonEuclideanGradientMethod
public import ReasLib.Optimization.Algorithms.ProximalGradient.AcceleratedProximalGradient
public import ReasLib.Optimization.Algorithms.ProximalGradient.AveragedProximalGradient
public import ReasLib.Optimization.Algorithms.ProximalGradient.Convergence
public import ReasLib.Optimization.Algorithms.ProximalGradient.ConvexConvergence
public import ReasLib.Optimization.Algorithms.ProximalGradient.ExtendedReal
public import ReasLib.Optimization.Algorithms.ProximalGradient.NesterovSmooth
public import ReasLib.Optimization.Algorithms.ProximalGradient.ProximalGradient
public import ReasLib.Optimization.Algorithms.Stepsize.Acceleration
public import ReasLib.Optimization.Algorithms.Stepsize.FixedIteration
public import ReasLib.Optimization.Algorithms.Stepsize.LineSearch
public import ReasLib.Optimization.Algorithms.Subgradient.SubgradientMethod
public import ReasLib.Optimization.Algorithms.Subgradient.SubgradientMethodConvergence
public import ReasLib.Optimization.Applications.FermatWeber
public import ReasLib.Optimization.Applications.NetworkUtility
public import ReasLib.Optimization.Constraints.FeasibleSet
public import ReasLib.Optimization.Constraints.Qualification
public import ReasLib.Optimization.Constraints.StrictFeasibilityMargin
public import ReasLib.Optimization.Duality.AugmentedLagrangian
public import ReasLib.Optimization.Duality.DualSuperlevelSet
public import ReasLib.Optimization.Duality.Lagrangian
public import ReasLib.Optimization.Duality.ValueFunction
public import ReasLib.Optimization.Optimality.ConstraintBoundary
public import ReasLib.Optimization.Optimality.DescentDirection
public import ReasLib.Optimization.Optimality.KKT
public import ReasLib.Optimization.Optimality.StationaryPoint
public import ReasLib.Optimization.Problems.CompositeProblem
public import ReasLib.Optimization.Problems.ConvexProgram
public import ReasLib.Optimization.Proximal.Affine
public import ReasLib.Optimization.Proximal.Basic
public import ReasLib.Optimization.Proximal.Indicator
public import ReasLib.Optimization.Proximal.Nonconvex
public import ReasLib.Optimization.Proximal.NonconvexEReal
public import ReasLib.Optimization.Proximal.Operators.HardThresholding
public import ReasLib.Optimization.Proximal.Operators.SoftThresholding
public import ReasLib.Optimization.Proximal.Quadratic
public import ReasLib.Optimization.Proximal.Radial
public import ReasLib.Optimization.Proximal.Real.Basic
public import ReasLib.Optimization.Proximal.Real.Existence
public import ReasLib.Optimization.Proximal.Real.Optimality
public import ReasLib.Optimization.Proximal.Scalar.AbsoluteValue
public import ReasLib.Optimization.Proximal.Scalar.Cubic
public import ReasLib.Optimization.Proximal.Scalar.Linear
public import ReasLib.Optimization.Proximal.Scalar.LogBarrier
public import ReasLib.Optimization.Proximal.Separable

@[expose] public section

/-! # Optimization

Public entry point for this mathematical topic. Individual modules support smaller imports.
-/

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Determinant
import ReasLib.Algebra.Module.Length
import ReasLib.Analysis.BoundedVariation.RiemannStieltjes
import ReasLib.Analysis.Fourier.Fejer
import ReasLib.LinearAlgebra.Quotient.Map
import ReasLib.NumberTheory.Adelic.Adeles.RingDefs
import ReasLib.NumberTheory.Adelic.CuspForms.AlgebraicForms
import ReasLib.NumberTheory.Adelic.CuspForms.ReproducingKernel
import ReasLib.NumberTheory.Adelic.Hecke.HeckeBasic
import ReasLib.NumberTheory.Adelic.Poincare.BesselSubgroup
import ReasLib.NumberTheory.Adelic.Poincare.MiddleGroupEmbedding
import ReasLib.NumberTheory.Adelic.QuotientMeasure.CocompactIntegrable
import ReasLib.NumberTheory.Adelic.QuotientMeasure.PeriodicMean
import ReasLib.NumberTheory.Adelic.Unitary.SpaceGram
import ReasLib.NumberTheory.Adelic.Witt.MaximalCompact
import ReasLib.NumberTheory.AlgebraicNumbers
import ReasLib.NumberTheory.Automorphic.CuspForms.Data.WeilDataOfE
import ReasLib.NumberTheory.Automorphic.CuspForms.PoincareSeries.FillingAdmissible
import ReasLib.NumberTheory.Automorphic.CuspForms.PoincareSeries.FillingData
import ReasLib.NumberTheory.Automorphic.CuspForms.PoincareSeries.LinkPairing
import ReasLib.NumberTheory.Automorphic.Hecke.Columns.ChainValuation
import ReasLib.NumberTheory.Automorphic.RamifiedEigenform
import ReasLib.NumberTheory.Benford
import ReasLib.NumberTheory.Chebyshev.ErrorTables
import ReasLib.NumberTheory.Chebyshev.Stieltjes
import ReasLib.NumberTheory.ClassFieldTheory.HeckeCharacter.LocalCharacters
import ReasLib.NumberTheory.CoefficientGcd
import ReasLib.NumberTheory.ComplexMultiplication.LocalHeight.EulerAdditionFormula
import ReasLib.NumberTheory.ComplexMultiplication.Reciprocity.SemilinearWeilLaw
import ReasLib.NumberTheory.ComplexMultiplication.Sigma.PadicSeriesDefs
import ReasLib.NumberTheory.Cyclotomic.Degree
import ReasLib.NumberTheory.Diophantine.Integer
import ReasLib.NumberTheory.Diophantine.IntegerCombinations
import ReasLib.NumberTheory.Diophantine.RegisterMachineSelector
import ReasLib.NumberTheory.DiophantineApproximation
import ReasLib.NumberTheory.ExplicitBounds.PrimeCounting
import ReasLib.NumberTheory.ExplicitBounds.PrimeCounting.Enclosures
import ReasLib.NumberTheory.ExplicitBounds.PrimeCounting.Initial
import ReasLib.NumberTheory.ExplicitBounds.Ramanujan
import ReasLib.NumberTheory.FunctionField.Adeles
import ReasLib.NumberTheory.FunctionField.TranscendenceBasis
import ReasLib.NumberTheory.Height.Projectivization
import ReasLib.NumberTheory.Hilbert10.Completeness
import ReasLib.NumberTheory.Hilbert10.DPRM
import ReasLib.NumberTheory.Hilbert10.DiophantineEncoding
import ReasLib.NumberTheory.Hilbert10.RecursiveEnumerability
import ReasLib.NumberTheory.Hilbert10.RepresentationReduction
import ReasLib.NumberTheory.Hilbert10.TupleCoding
import ReasLib.NumberTheory.IncreasingZeroBlocks
import ReasLib.NumberTheory.IntGCD
import ReasLib.NumberTheory.IntPrime
import ReasLib.NumberTheory.IntegerFamily
import ReasLib.NumberTheory.LSeries.CriticalLineApplications
import ReasLib.NumberTheory.LSeries.DivisorProducts
import ReasLib.NumberTheory.LSeries.SquarefreeCounting
import ReasLib.NumberTheory.LSeries.ZeroResolvent
import ReasLib.NumberTheory.LSeries.ZetaApproximation
import ReasLib.NumberTheory.LSeries.ZetaLogarithm
import ReasLib.NumberTheory.LSeries.ZetaZeroDensity
import ReasLib.NumberTheory.LogarithmicIntegral.AtTwo
import ReasLib.NumberTheory.Nat.BinaryExpansion
import ReasLib.NumberTheory.Nat.EuclideanAlgorithm
import ReasLib.NumberTheory.Nat.FieldsCode
import ReasLib.NumberTheory.Nat.FinsetGcd
import ReasLib.NumberTheory.Nat.Halving
import ReasLib.NumberTheory.Nat.NonnegativeCombination
import ReasLib.NumberTheory.NumberField.Ramification.EtaleCover
import ReasLib.NumberTheory.NumberField.SUnits.SelmerGroup
import ReasLib.NumberTheory.PadicComparison.Descent.ReductionModP
import ReasLib.NumberTheory.PadicComparison.Duality.IntegrationOverLine
import ReasLib.NumberTheory.PadicComparison.HodgeTate.HodgeTateVectors
import ReasLib.NumberTheory.PadicComparison.Primitive.PrimitivePeriods
import ReasLib.NumberTheory.PadicHodge.WachGamma.GaloisOnFrames
import ReasLib.NumberTheory.Padics.Localization
import ReasLib.NumberTheory.Padics.PrimeTo.ArithmeticBoundary
import ReasLib.NumberTheory.Padics.PrimeTo.SourceArithmetic
import ReasLib.NumberTheory.Padics.SqrtT
import ReasLib.NumberTheory.Padics.SquareCubeQuotient
import ReasLib.NumberTheory.PowerSums
import ReasLib.NumberTheory.PrimeCounting.ArithmeticProgressions
import ReasLib.NumberTheory.PrimeCounting.Mertens.Product
import ReasLib.NumberTheory.PrimeInterval.Gaps
import ReasLib.NumberTheory.PrimeNumberTheoremAnd.HadamardFactorization
import ReasLib.NumberTheory.PrimeNumberTheoremAnd.HoffsteinLockhart
import ReasLib.NumberTheory.PrimeNumberTheoremAnd.IEANTN.BKLNW.AnalyticBounds
import ReasLib.NumberTheory.PrimeNumberTheoremAnd.IEANTN.CH2.ContourShifting
import ReasLib.NumberTheory.PrimeNumberTheoremAnd.IEANTN.Chebyshev
import ReasLib.NumberTheory.PrimeNumberTheoremAnd.IEANTN.Erdos392
import ReasLib.NumberTheory.PrimeNumberTheoremAnd.IEANTN.FioriKadiriSwidinsky.FioriKadiriSwidinsky_tables
import ReasLib.NumberTheory.PrimeNumberTheoremAnd.IEANTN.FioriKadiriSwidinsky.IncompleteGamma
import ReasLib.NumberTheory.PrimeNumberTheoremAnd.IEANTN.Lcm.Criterion
import ReasLib.NumberTheory.PrimeNumberTheoremAnd.IEANTN.Mertens
import ReasLib.NumberTheory.PrimeNumberTheoremAnd.IEANTN.RosserSchoenfeld.Mertens
import ReasLib.NumberTheory.PrimeNumberTheoremAnd.IEANTN.RosserSchoenfeld.PrimeLowerFinite
import ReasLib.NumberTheory.PrimePolynomial
import ReasLib.NumberTheory.PrimePowerCounting
import ReasLib.NumberTheory.PythagoreanTriples
import ReasLib.NumberTheory.Rational.Quotient
import ReasLib.NumberTheory.Rational.SqrtTwo
import ReasLib.NumberTheory.Real.Exp
import ReasLib.NumberTheory.Shimura.Eigenspace.EigenQuotient
import ReasLib.NumberTheory.Shimura.TraceFormula.DefiniteTrace
import ReasLib.NumberTheory.Shimura.TraceFormula.MarkedEqDefinite
import ReasLib.NumberTheory.Shimura.Uniformisation.HolomorphicFamily
import ReasLib.NumberTheory.SiegelWeil.Mass.MassRatio
import ReasLib.NumberTheory.SiegelWeil.StrongApproximation.EqualRankConstant
import ReasLib.NumberTheory.Sieve.BrunTitchmarsh
import ReasLib.NumberTheory.Transcendental.AdjoinPi
import ReasLib.NumberTheory.Transcendental.LindemannWeierstrass.AlgebraicSubsetSums
import ReasLib.NumberTheory.Transcendental.LindemannWeierstrass.ExponentialProduct
import ReasLib.NumberTheory.Transcendental.LindemannWeierstrass.ExponentialRelation
import ReasLib.NumberTheory.Transcendental.LindemannWeierstrass.ImaginaryUnit
import ReasLib.NumberTheory.Transcendental.LindemannWeierstrass.IntegerCandidate
import ReasLib.NumberTheory.Transcendental.LindemannWeierstrass.IntegerNorm
import ReasLib.NumberTheory.Transcendental.LindemannWeierstrass.IntegralSubsetSums
import ReasLib.NumberTheory.Transcendental.LindemannWeierstrass.PrimeBound
import ReasLib.NumberTheory.Transcendental.LindemannWeierstrass.Roots
import ReasLib.NumberTheory.Zeta3Irrational.Basic
import ReasLib.NumberTheory.Zeta3Irrational.Equality
import ReasLib.RingTheory.LocalRing.TameSymbol.DiscreteValuationRing.Formula

/-!
# Number theory

This entry point includes arithmetic, prime counting, analytic number theory, and
Dirichlet L-functions. For the statements about zeros of L-functions, import
`ReasLib.NumberTheory.LSeries.RiemannHypothesis`.
-/

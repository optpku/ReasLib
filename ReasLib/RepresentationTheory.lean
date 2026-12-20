/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteCompactInput
import ReasLib.RepresentationTheory.CharacterTheory.ArtinDefs
import ReasLib.RepresentationTheory.CharacterTheory.CentralConvolution
import ReasLib.RepresentationTheory.CharacterTheory.CompactMean
import ReasLib.RepresentationTheory.CharacterTheory.ResidualIrreducibility
import ReasLib.RepresentationTheory.CompletedGroupRing.Continuous
import ReasLib.RepresentationTheory.Continuous.Quotients
import ReasLib.RepresentationTheory.Deformation.FixedDeterminant
import ReasLib.RepresentationTheory.DiscreteSeries.Bruhat.EichlerMaps
import ReasLib.RepresentationTheory.DiscreteSeries.Character.WeylTrace
import ReasLib.RepresentationTheory.DiscreteSeries.Holomorphic.HolomorphicChamber
import ReasLib.RepresentationTheory.DiscreteSeries.Holomorphic.NearMaximum
import ReasLib.RepresentationTheory.DiscreteSeries.RealPlace.BandLimits
import ReasLib.RepresentationTheory.DiscreteSeries.RealPlace.BesselCut
import ReasLib.RepresentationTheory.DiscreteSeries.RealPlace.VolumeKernel
import ReasLib.RepresentationTheory.DiscreteSeries.RestrictionLemma
import ReasLib.RepresentationTheory.GLn.Dual.ClassSum
import ReasLib.RepresentationTheory.Hecke.Level
import ReasLib.RepresentationTheory.Homological.CoinvariantsResolution
import ReasLib.RepresentationTheory.Homological.ContCohomology.Abelian
import ReasLib.RepresentationTheory.Homological.ContCohomology.DiscreteModule
import ReasLib.RepresentationTheory.Homological.GroupCohomology.Ext
import ReasLib.RepresentationTheory.LocalGL.Green.GreenTau
import ReasLib.RepresentationTheory.LocalGL.Iwahori.ExponentOfLabel
import ReasLib.RepresentationTheory.LocalGL.Iwahori.HeckeCounts
import ReasLib.RepresentationTheory.LocalGL.Tadic.ChainLemma
import ReasLib.RepresentationTheory.LocalGL.TaylorWiles.AuxPlaceOperators
import ReasLib.RepresentationTheory.LocalGL.TraceFormula.TraceComparison
import ReasLib.RepresentationTheory.MonoidAlgebra.Restriction
import ReasLib.RepresentationTheory.PermutationSign
import ReasLib.RepresentationTheory.Weil.Construction.FockThetaFunctions
import ReasLib.RepresentationTheory.Weil.Construction.GaussSumSign
import ReasLib.RepresentationTheory.Weil.Fock.CoefficientDecay
import ReasLib.RepresentationTheory.Weil.Fock.ReproducingFormula
import ReasLib.RepresentationTheory.Weil.GaussSum.LocalHomUnit
import ReasLib.RepresentationTheory.Weil.GaussSum.ShearInvariance
import ReasLib.RepresentationTheory.Weil.Lift.ExponentTheorems
import ReasLib.RepresentationTheory.Weil.MixedModel.EquivariantCoefficients
import ReasLib.RepresentationTheory.Weil.MixedModel.RapidSections
import ReasLib.RepresentationTheory.Weil.Seesaw.BesselGeneric
import ReasLib.RepresentationTheory.Weil.Seesaw.FramesForY
import ReasLib.RepresentationTheory.Weil.Seesaw.LiftCharacters
import ReasLib.RepresentationTheory.Weil.Seesaw.SeesawTheorem
import ReasLib.RepresentationTheory.Weil.Seesaw.UnfoldingStages
import ReasLib.RepresentationTheory.Weil.Unramified.HeckeTransfer
import ReasLib.RepresentationTheory.Weil.Unramified.SphericalHecke
import ReasLib.Topology.Algebra.Group.FiniteGeneration

/-!
# RepresentationTheory

This module is the subject-level entry point for the RepresentationTheory part of ReasLib.
-/

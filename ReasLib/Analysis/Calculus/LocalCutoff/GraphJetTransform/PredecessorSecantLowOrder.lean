/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.FiniteTaylorJet.OfFunctionOperations

/-!
# Low-order composition of derivative-constructed finite Taylor jets

This compatibility entry publicly re-exports the finite Taylor jet function-operation API,
including composition at order zero without regularity assumptions and at order one under
continuous differentiability at the corresponding points.
-/

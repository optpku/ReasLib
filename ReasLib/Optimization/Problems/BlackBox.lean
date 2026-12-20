/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Set.Defs

/-!
# Black-box optimization problem classes

A black-box problem class specifies a model of problems, a query-answer oracle
for each model element, and a set of states accepted at a fixed accuracy.
Reindexing along a map into the model composes that map with the oracle and
uses the same stopping criterion.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Section 1.2.
-/

@[expose] public section

universe u v w x

/-- A black-box optimization problem class consists of a model `Σ` of optimization problems,
a model-indexed class oracle `𝒪`, and a stopping criterion `𝒯_ε` given by the set of states
accepted at the chosen accuracy. -/
structure BlackBoxOptimizationProblemClass
    (Query : Type v) (Answer : Type w) (State : Type x) where
  /-- The model `Σ` of optimization problems. -/
  model : Type u
  /-- The class oracle `𝒪`, as a model-indexed family of fixed-problem oracles. -/
  oracle : model → Query → Answer
  /-- The fixed `ε`-stopping criterion `𝒯_ε`, as a set of states. -/
  stoppingCriterion : Set State

namespace BlackBoxOptimizationProblemClass

universe y

variable {Query : Type v} {Answer : Type w} {State : Type x} {Model : Type y}

/-- Reindex the model along a map into the original model, retaining the stopping criterion. -/
def reindexModel (P : BlackBoxOptimizationProblemClass Query Answer State)
    (f : Model → P.model) : BlackBoxOptimizationProblemClass Query Answer State :=
  { model := Model
    oracle := fun σ => P.oracle (f σ)
    stoppingCriterion := P.stoppingCriterion }

/-- The reindexed oracle answers a query by evaluating the original oracle at the image problem. -/
theorem reindexModel_oracle_apply (P : BlackBoxOptimizationProblemClass Query Answer State)
    (f : Model → P.model) (σ : Model) (q : Query) :
    (P.reindexModel f).oracle σ q = P.oracle (f σ) q := rfl

/-- Reindexing the model preserves the set of states accepted by the stopping criterion. -/
theorem reindexModel_stoppingCriterion (P : BlackBoxOptimizationProblemClass Query Answer State)
    (f : Model → P.model) :
    (P.reindexModel f).stoppingCriterion = P.stoppingCriterion := rfl

end BlackBoxOptimizationProblemClass

end

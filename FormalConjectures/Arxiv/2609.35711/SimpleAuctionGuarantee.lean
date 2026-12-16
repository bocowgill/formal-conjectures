/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil
public import FormalConjectures.Arxiv.«1404.2329».StraightJacketAuction

/-!
# The sharp revenue guarantee for separate selling or bundling

A seller offers independently valued items to one additive buyer. We use arbitrary marginal
laws on $[0,1]$, following the scaling and truncation reduction in §2.3.

## References

* Y. Giannakopoulos and J. Hahn,
  [On the power of determinism in multi-item auctions](https://arxiv.org/abs/2609.35711v3),
  equations (2)–(5) and the open question in §6.
-/

@[expose] public section

open MeasureTheory Set Arxiv.«1404.2329»
open scoped BigOperators

namespace Arxiv.«2609.35711»

/-- The joint valuation law when the item values have independent marginal laws $F_i$. -/
noncomputable def productPrior {m : ℕ} (F : Fin m → ProbabilityMeasure ℝ) :
    Measure (Fin m → ℝ) :=
  Measure.pi fun i ↦ (F i : Measure ℝ)

/-- The supremum of the expected revenue from one posted price for a value with law $\mu$
supported on $[0,b]$. A buyer whose value equals the price accepts. -/
noncomputable def postedPriceRevenue (μ : Measure ℝ) (b : ℝ) : ℝ :=
  sSup ((fun p : ℝ ↦ p * (μ (Ici p)).toReal) '' Icc 0 b)

/-- The sum of the optimal posted-price revenues for the individual items. -/
noncomputable def separateSellingRevenue {m : ℕ} (F : Fin m → ProbabilityMeasure ℝ) : ℝ :=
  ∑ i, postedPriceRevenue (F i : Measure ℝ) 1

/-- The optimal posted-price revenue for the grand bundle, whose value is the sum of the
item values. -/
noncomputable def bundlingRevenue {m : ℕ} (F : Fin m → ProbabilityMeasure ℝ) : ℝ :=
  postedPriceRevenue ((productPrior F).map fun x ↦ ∑ i, x i) m

/-- A nonnegative factor $C$ is a revenue guarantee if, for every product prior on the
unit cube, each feasible mechanism raises at most $C$ times the better posted-price
revenue. Bounding every mechanism also bounds the supremum of their revenues. -/
def IsRevenueGuarantee (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (m : ℕ) (F : Fin m → ProbabilityMeasure ℝ), 2 ≤ m →
    (∀ i, (F i : Measure ℝ) (Icc 0 1) = 1) →
    ∀ M : Mechanism m, M.IsFeasibleFor (productPrior F) →
      M.revenueFor (productPrior F) ≤ C * max (separateSellingRevenue F) (bundlingRevenue F)

/-- The unknown sharp approximation factor. -/
noncomputable def sharp_revenue_guarantee.answer : ℝ := by
  sorry

/-- What is the smallest factor $C$ such that $\mathsf{REV}\le C\max\{\mathsf{SREV},
\mathsf{BREV}\}$ for one additive buyer with independent item values?
Theorem 1.1 and Theorem D.1 give the bounds $2.19<C\le 2.5$. -/
@[category research open, question value, AMS 68 91]
theorem sharp_revenue_guarantee :
    IsLeast {C : ℝ | IsRevenueGuarantee C} sharp_revenue_guarantee.answer := by
  sorry

end Arxiv.«2609.35711»

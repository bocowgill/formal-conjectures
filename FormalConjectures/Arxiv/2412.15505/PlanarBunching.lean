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

/-!
# Boundary regularity and bunching in the planar Rochet–Choné model

Buyers' types are uniform on a bounded convex planar domain. A buyer of type $x$ values
product $q$ at $x \cdot q$, and the monopolist produces it at cost $\lVert q\rVert^2/2$.

## References

* R. J. McCann, C. Rankin, and K. S. Zhang,
  [The monopolist's free boundary problem in the plane](https://arxiv.org/abs/2412.15505v4),
  equation (1), §1.2, and Remark 1.9.
* S. Chen, A. Figalli, and Y. R.-Y. Zhang, [Global regularity and free boundary geometry in the
  planar Choné–Rochet model](https://arxiv.org/abs/2603.21196v1), Theorem 1.1.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace

namespace Arxiv.«2412.15505».Planar

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A type domain is a nonempty bounded open convex subset of the nonnegative quadrant. -/
def IsTypeDomain (X : Set Plane) : Prop :=
  X.Nonempty ∧ IsOpen X ∧ Bornology.IsBounded X ∧ Convex ℝ X ∧ X ⊆ {x | ∀ i, 0 ≤ x i}

/-- An admissible indirect utility is nonnegative, convex, and lower semicontinuous on the
closed type domain. -/
def IsAdmissible (X : Set Plane) (u : Plane → ℝ) : Prop :=
  (∀ x ∈ closure X, 0 ≤ u x) ∧ ConvexOn ℝ (closure X) u ∧ LowerSemicontinuousOn u (closure X)

/-- The nonnegative objective in equation (1), integrated over the type domain. -/
noncomputable def objective (X : Set Plane) (u : Plane → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in X, ENNReal.ofReal (‖gradient u x - x‖ ^ 2 / 2 + u x)

/-- An admissible utility that minimizes the objective among all admissible utilities. -/
def IsMinimizer (X : Set Plane) (u : Plane → ℝ) : Prop :=
  IsAdmissible X u ∧ IsMinOn (objective X) {v | IsAdmissible X v} u

/-- The types in the closed domain that receive allocation $q$. -/
def allocationFiber (X : Set Plane) (u : Plane → ℝ) (q : Plane) : Set Plane :=
  {x ∈ closure X | gradientWithin u (closure X) x = q}

/-- The allocation fiber containing the type $x$ in the closed domain. -/
def leaf (X : Set Plane) (u : Plane → ℝ) (x : Plane) : Set Plane :=
  allocationFiber X u (gradientWithin u (closure X) x)

/-- The customization region $\Omega_2$ consists of types in the closed domain that are the
only members of their allocation fibers. -/
def customizationRegion (X : Set Plane) (u : Plane → ℝ) : Set Plane :=
  {x ∈ closure X | leaf X u x = {x}}

/-- The bunching region consists of types whose allocation fiber has affine dimension one. -/
def bunchingRegion (X : Set Plane) (u : Plane → ℝ) : Set Plane :=
  {x ∈ closure X | Module.finrank ℝ (affineSpan ℝ (leaf X u x)).direction = 1}

/-- An outward normal at $x$ is a unit vector whose supporting half-plane through $x$
contains the domain. -/
def IsOutwardUnitNormal (X : Set Plane) (x n : Plane) : Prop :=
  x ∈ frontier X ∧ ‖n‖ = 1 ∧ ∀ y ∈ X, ⟪y - x, n⟫ ≤ 0

/-- Smooth points of the boundary, described locally by a smooth equation with nonzero
gradient. -/
def smoothBoundary (X : Set Plane) : Set Plane :=
  {x ∈ frontier X | ∃ (r : ℝ) (f : Plane → ℝ), 0 < r ∧
    ContDiffOn ℝ ∞ f (Metric.ball x r) ∧ gradient f x ≠ 0 ∧
      frontier X ∩ Metric.ball x r = {y ∈ Metric.ball x r | f y = 0}}

/-- Tame bunches meet the boundary at a single smooth point where the allocation distortion
has a positive outward normal component. -/
def tameBunchingRegion (X : Set Plane) (u : Plane → ℝ) : Set Plane :=
  {x ∈ bunchingRegion X u | ∃ x₀ ∈ smoothBoundary X, ∃ n,
    leaf X u x ∩ frontier X = {x₀} ∧ IsOutwardUnitNormal X x₀ n ∧
      0 < ⟪gradientWithin u (closure X) x₀ - x₀, n⟫}

/-- Stray bunches meet the boundary at a single point with a well-defined outward normal.
The normal component of the allocation distortion there is zero. -/
def strayBunchingRegion (X : Set Plane) (u : Plane → ℝ) : Set Plane :=
  {x ∈ bunchingRegion X u | ∃ x₀ n, leaf X u x ∩ frontier X = {x₀} ∧
    IsOutwardUnitNormal X x₀ n ∧ (∀ m, IsOutwardUnitNormal X x₀ m → m = n) ∧
      ⟪gradientWithin u (closure X) x₀ - x₀, n⟫ = 0}

/-- Is every minimizer on a nonempty bounded open convex planar domain $X$ of class $C^1$
on $\overline{X}$? Chen, Figalli, and Zhang state this in Theorem 1.1. In Remark 1.9, McCann,
Rankin, and Zhang identify a gap in the boundary estimate used in the proof. -/
@[category research open, question, AMS 35 49 91]
theorem global_c1_boundary_regularity (X : Set Plane) (hNonempty : X.Nonempty)
    (hOpen : IsOpen X) (hBounded : Bornology.IsBounded X) (hConvex : Convex ℝ X)
    (u : Plane → ℝ) (hu : IsMinimizer X u) : ContDiffOn ℝ 1 u (closure X) := by
  sorry

/-- For a minimizer that is $C^1$ up to the boundary of a planar type domain, the union of
stray bunches has zero area, as conjectured in §1.2. -/
@[category research open, AMS 35 49 91]
theorem stray_bunching_volume_zero (X : Set Plane) (hX : IsTypeDomain X) (u : Plane → ℝ)
    (hu : IsMinimizer X u) (hc : ContDiffOn ℝ 1 u (closure X)) :
    volume (strayBunchingRegion X u) = 0 := by
  sorry

/-- At the fixed-boundary endpoint $x_0$ of a tame bunch through a free-boundary point $x_1$,
the bunch length $D(x)=\operatorname{diam}(\tilde{x})$ is Lipschitz on
$B_\varepsilon(x_0)\cap\partial X$ for some $\varepsilon>0$. The minimizer is $C^1$ on the
closed domain and $C^{1,1}$ near the entire bunch. This is the open problem following
Theorem 1.3. -/
@[category research open, AMS 35 49 91]
theorem tame_bunch_length_locally_lipschitz (X : Set Plane) (hOpen : IsOpen X)
    (hBounded : Bornology.IsBounded X) (hConvex : Convex ℝ X) (u : Plane → ℝ)
    (hu : IsMinimizer X u) (hc : ContDiffOn ℝ 1 u (closure X)) (x₀ x₁ : Plane)
    (hx₁ : x₁ ∈ frontier (bunchingRegion X u) ∩ frontier (customizationRegion X u) ∩ X)
    (ht : x₁ ∈ tameBunchingRegion X u) (hEnd : leaf X u x₁ ∩ frontier X = {x₀})
    (hray : ∃ r > 0, ∃ K,
      LipschitzOnWith K (gradientWithin u (closure X))
        {y ∈ closure X | Metric.infDist y (leaf X u x₁) < r}) :
    ∃ ε > 0, ∃ K,
      LipschitzOnWith K (fun x ↦ Metric.diam (leaf X u x)) (Metric.ball x₀ ε ∩ frontier X) := by
  sorry

end Arxiv.«2412.15505».Planar

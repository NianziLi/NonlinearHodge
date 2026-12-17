import ComplexFiberBundle.Geometry.HodgeVariation.HiggsPrincipalComparison

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {P E S G ι κ η α Z : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {A : Atlas P E S G ι} {D : Charts S (Fin 2 → ℝ) α} {H : Charts G Z η} {e : η}
    {j : CurveAtlas S κ} {u : FixedTensor ι E Z}

variable (U : FramedAtlas A j H u) (pr : Principal A D H)

/-- Curve coordinate and group coordinate relative to the given section
and a fixed right translation. -/
def frameCoords (i : κ) (k : η) (g : G) (p : P) : ℂ × Z :=
  (j.e i (A.π p),H.c k (U.ratio pr i p * g⁻¹))

/-- Reconstruct a point from the section and the translated group coordinate. -/
def framePoint (i : κ) (k : η) (g : G) (y : ℂ × Z) : P :=
  A.R ((H.c k).symm y.2 * g) (U.σ i y.1)

/-- Reconstructing a point in its original fiber after translating
the coordinate by the fixed group element leaves the point unchanged. -/
theorem recover_translated_coords {i : κ} {k : η} {g : G} {p : P}
    (hi : A.π p ∈ (j.e i).source) (hk : U.ratio pr i p * g⁻¹ ∈ (H.c k).source) :
    U.framePoint i k g (U.frameCoords pr i k g p) = p := by
  simp only [framePoint,frameCoords,(H.c k).left_inv hk,inv_mul_cancel_right]
  exact U.recover pr i p hi

/-- Real smoothness in both directions between the curve and the
surface charts, at every point of their common domain. -/
def CurveCompatible (j : CurveAtlas S κ) (D : Charts S (Fin 2 → ℝ) α) : Prop :=
  ∀ i t x, x ∈ (j.e i).source → x ∈ (D.c t).source →
    ContDiffAt ℝ ∞ (j.e i ∘ (D.c t).symm) (D.c t x) ∧
    ContDiffAt ℝ ∞ (D.c t ∘ (j.e i).symm) (j.e i x)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end

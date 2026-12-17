import ComplexFiberBundle.Geometry.ParallelTransport.FlatFirstIntegral

/-! # Local first integrals for the original holomorphic lift over a curve -/

noncomputable section
set_option quotPrecheck false

open Set Filter Topology Metric
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.FlatCharts

/-- A curve with its given scalar complex atlas. -/
def scalarComplexManifold (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ,ℂ) ⊤ S] [T2Space S] [SecondCountableTopology S] :
    ComplexManifold where
  carrier := S
  model := ℂ

section

local notation "IC" => 𝓘(ℂ,ℂ)

variable {X : ComplexManifold} {S V ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold IC ⊤ S] [T2Space S] [SecondCountableTopology S]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SecondCountableTopology V]
  {f : X.carrier → S} {U : CoverDolbeault.OpenCover X.carrier ι}
  (k : AdaptedFrames.Atlas (E := X.model) (B := ℂ) f U V)
  (σ : k.HolomorphicLift)

local notation "IX" => 𝓘(ℂ,X.model)
local notation "IV" => 𝓘(ℂ,V)
local notation "IP" => (𝓘(ℂ,ℂ).prod 𝓘(ℂ,V))

/-- Local horizontal first integrals on the original total space follow
from the holomorphic slope of the given lift and joint complex Picard
iteration. -/
theorem curve_firstIntegral
    (inverseHol : ∀ i (x : U.U i), MDifferentiableAt IP IX (k.chart i).symm (k.chart i x.val))
    (x : X.carrier) :
    Nonempty (FirstIntegral (X := X) (B := scalarComplexManifold S) (f := f)
      σ.val (PeriodCoordinates.vectorComplexManifold V) x) := by
  apply flat_firstIntegral (B := scalarComplexManifold S) k σ inverseHol _ x
  intro i q hq u v
  change ℂ at u v
  change ℂ × V at q
  let H : ℂ → (ℂ × V) → (ℂ × V) := coordinateHorizontal (B := scalarComplexManifold S) k σ i
  have scale (c : ℂ) : H c = fun w => c • H 1 w := by
    funext w
    let A : ℂ →L[ℂ] V := coordinateSlope (B := scalarComplexManifold S) k σ i w
    change (c, A c) = c • ((1 : ℂ), A 1)
    have hh := A.map_smul c 1
    rw [smul_eq_mul, mul_one] at hh
    rw [hh]
    simp [smul_eq_mul]
  have diff : DifferentiableAt ℂ (H 1) q := by
    apply DifferentiableOn.differentiableAt _ ((k.chart i).open_target.mem_nhds hq)
    exact (differentiableOn_const (1 : ℂ)).prodMk
      ((coordinateSlope_holomorphic (B := scalarComplexManifold S) k σ inverseHol i).clm_apply
        (differentiableOn_const (1 : ℂ)))
  change fderiv ℂ (H v) q (H u q) = fderiv ℂ (H u) q (H v q)
  rw [scale v, scale u, fderiv_fun_const_smul diff v, fderiv_fun_const_smul diff u]
  simp only [smul_apply, map_smul, smul_comm v u]

end

end NonlinearHodge.PaperGeometry.FlatCharts

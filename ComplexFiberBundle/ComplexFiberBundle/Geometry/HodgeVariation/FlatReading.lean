import ComplexFiberBundle.Geometry.HodgeVariation.FlatCurvature
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeReading

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

variable {Q E S G ι κ κ₀ η Z : Type*}
  [TopologicalSpace Q] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {A : Atlas Q E S G ι} {j : CurveAtlas S κ} {D : Charts S (Fin 2 → ℝ) κ₀}
  {H : Charts G Z η} {e : η} {u u' : FixedTensor ι E Z}
  {F : Frame A} {L : LieCharts G} {a : Connection L S} {R : Set Q} {adjoint : Z → Z}
  [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

theorem curvature_of_interpreted_velocity (U : FramedAtlas A j H u) (pr : Principal A D H)
    (hg : ComplexSemisimple H e) (hread : Interprets A u' R H e adjoint a F) :
    letI := hg.chartRing
    letI := hg.chartAlgebra
    ∀ (P : HiggsData (U.asAdjoint pr hg)) {B : κ → ℂ → Z},
      (∀ i z, z ∈ (j.e i).target → ∀ l : Z →ₗ[ℂ] ℂ,
        ContDiffAt ℝ ∞ (fun w => l (B i w)) z) →
      (∀ i z, z ∈ (j.e i).target → ∀ y : Z, ChernAt P i (fun _ => y) z ⁅B i z,y⁆) →
      (∀ (i : κ) (z : ℂ), z ∈ (j.e i).target → ∀ f : S → Q,
        (∀ᶠ y in 𝓝 ((j.e i).symm z), A.π (f y) = y) →
        FlatAt A u' R H e adjoint f ((j.e i).symm z) →
        let g := fun w => U.ratio pr i (f ((j.e i).symm w))
        ContinuousAt g z ∧ DifferentiableAt ℝ (fun ξ => H.c e (g ξ * (g z)⁻¹)) z ∧
          ∀ d, rightVelocity H e g z d =
            -(d • (B i z + higgsPart P i z) + conj d • adjointPart P i z)) →
      ∀ i z, z ∈ (j.e i).target →
        DbarAt (B i) z ⁅higgsPart P i z,adjointPart P i z⁆ := by
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  intro P B hs hm hv i z hz
  let x := (j.e i).symm z
  let f := fun y => A.R (a.val x y) (F.value y)
  have hfx : f x = A.R 1 (F.value x) := by unfold f; rw [a.property.1 x]
  have hp (w : S) : ∀ᶠ y in 𝓝 w, A.π (f y) = y := Eventually.of_forall fun y => F.fiber y _
  have hf : ∀ᶠ y in 𝓝 x, FlatAt A u' R H e adjoint f y :=
    (hread f x 1 hfx (hp x)).mpr (Eventually.of_forall fun _ => by rw [mul_one])
  let g := fun w => U.ratio pr i (f ((j.e i).symm w))
  refine curvature_of_right_velocity hg P i z hz (B := B i) (g := g) (hs i z hz) (hm i z hz) ?_
  have ht : Tendsto (j.e i).symm (𝓝 z) (𝓝 x) := ((j.e i).continuousAt_symm hz).tendsto
  filter_upwards [(j.e i).open_target.mem_nhds hz,ht.eventually hf] with w hw hfw
  exact hv i w hw f (hp _) hfw

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
import ComplexFiberBundle.Geometry.HodgeVariation.SliceTensorValues
import ComplexFiberBundle.Geometry.Energy.CoarseHorizontal

noncomputable section
open Complex Filter
open scoped Manifold Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
open BeltramiEnergy Dirichlet Dirichlet.Parametric
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {U X ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [TopologicalSpace X] {j : CurveAtlas X ι}

/-- Use the inverse of the classifying change of marking in the central atlas. -/
def SliceMotion.of_inverse {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ChartedSpace H X] (j : CurveAtlas X ι) (α : U → X → X)
    (h₀ : ∀ x, α 0 x = x)
    (hm : ∀ x, ContMDiffAt ((𝓘(ℝ,U)).prod (𝓘(ℝ,H))) 𝓘(ℝ,H) ∞
        (fun p : U × X => α p.1 p.2) (0,x))
    (hc : ∀ i x, x ∈ (j.e i).source → ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,ℂ) ∞ (j.e i) x)
    (hd : ∀ i z, z ∈ (j.e i).target → ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,H) ∞ (j.e i).symm z) :
    SliceMotion j U where
  α := α
  init := h₀
  cont x := (hm x).continuousAt.comp (f := fun t : U => (t,x))
    (continuousAt_id.prodMk_nhds continuousAt_const)
  sm i z hz := by
    let f (p : U × ℂ) := (p.1,(j.e i).symm p.2)
    have hf : ContMDiffAt 𝓘(ℝ,U × ℂ) ((𝓘(ℝ,U)).prod 𝓘(ℝ,H)) ∞ f (0,z) :=
      contDiffAt_fst.contMDiffAt.prodMk ((hd i z hz).comp (f := Prod.snd) (0,z)
        contDiffAt_snd.contMDiffAt)
    have ha := (hm ((j.e i).symm z)).comp (f := f) (0,z) hf
    have hs : α 0 ((j.e i).symm z) ∈ (j.e i).source := by rw [h₀];exact (j.e i).map_target hz
    exact contMDiffAt_iff_contDiffAt.mp ((hc i _ hs).comp (0,z) ha)

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {J : AdjointFrames j L}
    {P : HiggsData J} {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {σ : U → E}
    {r : E → (ι → ℂ → ℂ) × (ι → ℂ → L) × (ι → ℂ → L)}

theorem SliceValues.intertwines_of_base_reading
    (R : SliceValues P σ r) (m : SliceMotion j U) (F : Family B j) (π : U → B)
    (hb : ∀ i z, z ∈ (j.e i).target → ∀ᶠ x in 𝓝 0,
      R.base i (x,m.localMap i (x,z),m.spatial i (x,z) 1) =
      m.spatial i (x,z) (structureAt (higgsFactor * (F.m (π x - π 0)).v i z) 1))
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ∀ᶠ x in 𝓝 0, π x = π 0 → R.intertwines m i x z := by
  filter_upwards [hb i z hz] with x hx
  intro he
  rw [he,sub_self,F.center i z hz,mul_zero,structure_zero,mul_one] at hx
  exact hx

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
end

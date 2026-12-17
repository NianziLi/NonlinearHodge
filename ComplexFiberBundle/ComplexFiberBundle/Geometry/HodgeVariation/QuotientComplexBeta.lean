import ComplexFiberBundle.Geometry.HodgeVariation.QuotientTwistedSimpson

noncomputable section
open Complex LieAlgebra
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic

open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
open ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber

open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D} {U : Set S} {s : S}


variable {t : S} (N : MarkedNeighborhood A s) (M : MarkedNeighborhood A t)
    {H : D ≃ Part L A U} {C : GeometricChart plots} {a : C.D.Pts}
    {B : QuotientChart L (curveCoordinates A)} {b : B.D.Pts} {r : S}


namespace ProductGerm

variable {N} (k : ProductGerm H (flatProduct N L).product C a B b r)


variable {X₀ ι : Type*} [TopologicalSpace X₀] {j : CurveAtlas X₀ ι}
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {J : AdjointFrames j 𝔤}
  [FiniteDimensional ℂ 𝔤] {P : HiggsData J} {D₀ : PrincipalJet J}
  {M₀ : HitchinConnection P D₀}



namespace JointReading
variable {k} (τ : JointReading k M₀)
variable [T2Space X₀] [CompactSpace X₀]
open ComplexFiberBundle.Geometry.Energy

variable {Y W : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {y : Y} {θ : Y ≃ₗ[ℂ] SemiharmonicTangent M₀} {χ : Y → W}
    {F : Coord C.D.dim → Y} {ψ : W → Coord B.D.dim}

/-- A holomorphic change in the fixed marked fiber converts the
local character coordinates to the ambient de Rham quotient chart. -/
structure Slice (τ : JointReading k M₀)
    (F : Coord C.D.dim → Y) (θ : Y ≃ₗ[ℂ] SemiharmonicTangent M₀)
    (y : Y) (χ : Y → W) (ψ : W → Coord B.D.dim) : Prop where
  center : F a.val = y
  hf : DifferentiableAt ℂ F a.val
  tangent : ∀ v, τ.total v = θ (fderiv ℂ F a.val v)
  dh : DifferentiableAt ℝ χ y
  chart : DifferentiableAt ℂ ψ (χ y)
  reads : (fun z => (k.Z z).2) =ᶠ[𝓝 a.val] ψ ∘ χ ∘ F

omit [T2Space X₀] [CompactSpace X₀] in
theorem read_velocity (h : τ.Slice F θ y χ ψ) (v : Coord C.D.dim) :
    (k.E v).2.val =
      fderiv ℂ ψ (χ y) (fderiv ℝ χ y (θ.symm (τ.total v))) := by
  have hχ : HasFDerivAt χ (fderiv ℝ χ y) (F a.val) := by
    rw [h.center]; exact h.dh.hasFDerivAt
  have hψ : HasFDerivAt ψ ((fderiv ℂ ψ (χ y)).restrictScalars ℝ) (χ (F a.val)) := by
    rw [h.center]; exact h.chart.hasFDerivAt.restrictScalars ℝ
  have hd := (hψ.comp a.val (hχ.comp a.val
    (h.hf.hasFDerivAt.restrictScalars ℝ))).congr_of_eventuallyEq h.reads
  have he := k.diff.hasFDerivAt.snd.unique hd
  have eq := DFunLike.congr_fun he v
  rw [h.tangent,θ.symm_apply_apply]
  change (fderiv ℝ k.Z a.val v).2 = _ at eq
  rw [k.velocity] at eq
  exact eq

theorem coordinate_apply (h : τ.Slice F θ y χ ψ) (u : V P) :
    (τ.coordinate u).val =
      fderiv ℂ ψ (χ y) (fderiv ℝ χ y (θ.symm (intoKernel M₀ u).val)) := by
  have he := τ.read_velocity h (τ.harmonic.symm u).val
  rw [τ.restricted] at he
  have e : τ.vertical (τ.harmonic.symm u) = intoKernel M₀ u :=
    τ.vertical.apply_symm_apply _
  rw [e] at he
  exact he

def Compatible : Prop :=
  ∀ u : V P, (τ.coordinate (VerticalHarmonic.A P u)).val = I • (τ.coordinate u).val

theorem compatible (h : τ.Slice F θ y χ ψ)
    (ha : ∀ u : V P,
      fderiv ℝ χ y (θ.symm (intoKernel M₀ (VerticalHarmonic.A P u)).val) =
      I • fderiv ℝ χ y (θ.symm (intoKernel M₀ u).val)) : τ.Compatible := by
  intro u
  rw [τ.coordinate_apply h,τ.coordinate_apply h,ha,map_smul]

theorem beta_i (h : τ.Compatible) (v : ↥(verticalTangent B s b)) :
    τ.beta (I • v : ↥(verticalTangent B s b)) = I • τ.beta v := by
  obtain ⟨u,hu⟩ := τ.coordinate.surjective v
  have he : τ.coordinate (VerticalHarmonic.A P u) = (I • v : ↥(verticalTangent B s b)) := by
    apply Subtype.ext
    rw [h u,hu]
    rfl
  apply (τ.beta_complex _ _).mp
  erw [← he,τ.complex_rate,hu]

def betaComplex (h : τ.Compatible) :
    ↥(verticalTangent B s b) ≃ₗ[ℂ] LinearMap.ker τ.π :=
  let e : ↥(verticalTangent B s b) ≃ₗ[ℝ] LinearMap.ker τ.π := τ.beta
  { toEquiv := e.toEquiv
    map_add' := map_add e
    map_smul' := by
      intro z v
      change e (z • v) = z • e v
      have he : e (I • v) = I • e v := τ.beta_i h v
      rw [← re_add_im z,add_smul,add_smul,mul_smul,mul_smul]
      simp only [Complex.coe_smul,map_add,map_smul,he] }

end JointReading
end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end

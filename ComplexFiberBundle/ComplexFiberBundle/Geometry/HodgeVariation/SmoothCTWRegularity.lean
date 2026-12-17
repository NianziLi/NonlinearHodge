import ComplexFiberBundle.Geometry.HodgeVariation.SmoothCentralForm
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothMarkedDagger
noncomputable section
open Complex Filter
open scoped ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open BeltramiEnergy Set Dirichlet Dirichlet.Parametric
open ProductVariation


open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open OrbitDefect OrbitDefect.ProductChart
open DeRhamCharts DeRhamCharts.DifferentialModuli.Comparison
open NzLean.VariationNonabelianHodgeStructure NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

variable {X ι U : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [ConnectedSpace G] [T2Space G] {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {L : ComplexLieChart e} {K : Subgroup G}


open OrbitDefect.Marked OrbitDefect.JointReal

variable {Ω B Y V D E κ : Type*} [TopologicalSpace B] [TopologicalSpace Y]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {O : FiniteSlices Ω} {k : O.I} {p : Ω → B} {N : ComplexBase B}
    {A : Atlas Y D X G κ} {u₀ : FixedTensor κ D (Coord d)}
    {σ : Coord (O.d k) → E}
    {r : E → (ι → ℂ → ℂ) × (ι → ℂ → Coord d) × (ι → ℂ → Coord d)}

local notation "M₀" => Coord (N.dim (p (O.label k 0)))
local notation "Π₀" => O.baseExpression k p N

/-- Regularity in the reference frames of both signed moving Higgs
coefficients and their compact adjoints. The hypotheses are stated
on the original tensors and on local lifts of the reduction. -/
theorem smooth_ctw_marked_fields (ss : SemisimpleGroup G) (s : Isom.Cartan L K)
    (hp : N.plots (O.dom k) (p ∘ O.w k))
    (W : FramedAtlas A j (LieCharts.ofComplex e L).dolbeaultCharts u₀)
    (h₀ : fixedPair A (LieCharts.ofComplex e L).dolbeaultCharts 1 V u₀)
    {u : Coord (O.d k) → FixedTensor κ D (Coord d)}
    (hu : ∀ᶠ y in 𝓝 0, fixedPair A (LieCharts.ofComplex e L).dolbeaultCharts 1 V (u y))
    (hs : ∀ l q, q ∈ (A.c l).target → ContDiffAt ℝ ∞
      (fun a : Coord (O.d k) × D => (u a.1).Φ l a.2) (0,q))
    (m : SliceMotion j (Coord (O.d k))) (F : Family M₀ j)
    (τ : Coord (O.d k) → ι → ℂ → Coord d →ₛₗ[starRingEnd ℂ] Coord d)
    (hτ : ∀ i z, z ∈ (j.e i).target → ∃ g : Coord (O.d k) × ℂ → G,
      Into (LieCharts.ofComplex e L).dolbeaultCharts g (0,z) ∧ ∀ᶠ a in 𝓝 ((0 : Coord (O.d k)),z), ∀ v, τ a.1 i a.2 v =
        adjointAt (LieCharts.ofComplex e L).dolbeaultCharts 1 (g a) (s.adjoint (adjointAt (LieCharts.ofComplex e L).dolbeaultCharts 1 (g a)⁻¹ v))) :
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    ∀ {J : AdjointFrames j (Coord (LieCharts.ofComplex e L).dim)} {P : HiggsData J}
      (R : SliceValues P σ r), CentralForm W u R.form →
      let a := ctwField R m F Π₀
      let b := ctwAdjoint (L:=Coord (LieCharts.ofComplex e L).dim) m τ
      SmoothField j 0 a ∧ SmoothAdjoint j 0 b ∧
      SmoothField j 0 (fun y i z => b y i z (a y i z)) ∧
      SmoothField j 0 (fun y i z => -a y i z) ∧
      SmoothField j 0 (fun y i z => b y i z (-a y i z)) := by
  intro hg inst₁ inst₂ J P R h a b
  have hπ : ContDiffAt ℝ ∞ Π₀ 0 :=
    (O.base_analytic k p N hp).contDiffAt.restrict_scalars ℝ
  have ha : SmoothField j 0 a :=
    ctwField_smooth R m F Π₀ hπ (central_form_smooth h₀ hu h hs)
  have hb : SmoothAdjoint j 0 b := marked_dagger_smooth ss s m τ hτ
  exact ⟨ha,hb,hb.apply ha,ctw_negative_smooth R m F Π₀ ha hb⟩

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end

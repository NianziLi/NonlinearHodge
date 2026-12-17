import ComplexFiberBundle.Geometry.HodgeVariation.NegativeFrameVelocity

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

section

variable {Q E S G ι κ κ₀ η Z : Type*}
  [TopologicalSpace Q] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {A : Atlas Q E S G ι} {j : CurveAtlas S κ} {D : Charts S (Fin 2 → ℝ) κ₀}
  {H : Charts G Z η} {e : η} {u : FixedTensor ι E Z}
  {M : LieCharts G} [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

def movingRatio (U : FramedAtlas A j H u) (pr : Principal A D H)
    (a : Connection M S) (f : Frame A) (i : κ) (x : S) (w : ℂ) : G :=
  let y := (j.e i).symm w
  U.ratio pr i (A.R (a.val x y) (f.value y))

/-- Local transport of a pointwise frame in holomorphic coordinates. -/
def ReadsVelocity (U : FramedAtlas A j H u) (pr : Principal A D H)
    (_hg : ComplexSemisimple H e) (a : Connection M S) (f : Frame A)
    (p q : κ → ℂ → Z) : Prop :=
  ∀ i z, z ∈ (j.e i).target →
    let g := movingRatio U pr a f i ((j.e i).symm z)
    ∀ᶠ w in 𝓝 z, ContinuousAt g w ∧
      DifferentiableAt ℝ (fun ξ => H.c e (g ξ * (g w)⁻¹)) w ∧
      ∀ d : ℂ, rightVelocity H e g w d = -(d • p i w + conj d • q i w)

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
theorem reads_of_interprets (U : FramedAtlas A j H u) (pr : Principal A D H)
    (hg : ComplexSemisimple H e) {a : Connection M S} {f : Frame A} {v : FixedTensor ι E Z}
    {R : Set Q} {σ : Z → Z} {p q : κ → ℂ → Z}
    (hread : Interprets A v R H e σ a f)
    (hv : ∀ i w, w ∈ (j.e i).target → ∀ s : S → Q,
      (∀ᶠ y in 𝓝 ((j.e i).symm w), A.π (s y) = y) →
      FlatAt A v R H e σ s ((j.e i).symm w) →
      let g := fun ξ => U.ratio pr i (s ((j.e i).symm ξ))
      ContinuousAt g w ∧ DifferentiableAt ℝ (fun ξ => H.c e (g ξ * (g w)⁻¹)) w ∧
        ∀ d, rightVelocity H e g w d = -(d • p i w + conj d • q i w)) :
    ReadsVelocity U pr hg a f p q := by
  intro i z hz
  let x := (j.e i).symm z
  let s := fun y => A.R (a.val x y) (f.value y)
  have hs : s x = A.R 1 (f.value x) := by unfold s; rw [a.property.1]
  have hp (w : S) : ∀ᶠ y in 𝓝 w, A.π (s y) = y := Eventually.of_forall fun _ => f.fiber _ _
  have hf : ∀ᶠ y in 𝓝 x, FlatAt A v R H e σ s y :=
    (hread s x 1 hs (hp x)).mpr (Eventually.of_forall fun _ => by rw [mul_one])
  filter_upwards [(j.e i).open_target.mem_nhds hz,((j.e i).continuousAt_symm hz).eventually hf]
    with w hw ht
  exact hv i w hw s (hp _) ht

end

open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] [T2Space G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {L : ComplexLieChart e} {K : Subgroup G}

local notation "Λ" => LieCharts.ofComplex e L
local notation "H₀" => LieCharts.dolbeaultCharts (LieCharts.ofComplex e L)
variable {Q E S ι κ α F : Type*}
    [TopologicalSpace Q] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F]
    {A : Atlas Q E S G ι} {D : Charts S (Fin 2 → ℝ) α}
    {j : CurveAtlas S κ} {u : FixedTensor ι E (Coord d)} {R : Set Q}
    {i : κ} {z : ℂ}

open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

theorem read_negative_velocity (U : FramedAtlas A j H₀ u) (pr : Principal A D H₀)
    (hg : ComplexSemisimple H₀ 1) (hu : fixedPair A H₀ 1 F u)
    (hj : CurveCompatible j D) (σ : Cartan L K) (hR : Reduction A K R)
    {c : κ → ℂ → G}
    (hc : ∀ i z, z ∈ (j.e i).target → A.R (c i z) (U.σ i z) ∈ R ∧ ProductChart.Into H₀ (c i) z)
    (P : letI := hg.chartRing; letI := hg.chartAlgebra; HiggsData (U.asAdjoint pr hg))
    (hφ : letI := hg.chartRing; letI := hg.chartAlgebra; P.H.a = U.table)
    (hdag : letI := hg.chartRing; letI := hg.chartAlgebra
      ∀ i z, z ∈ (j.e i).target → ∀ g, A.R g (U.σ i z) ∈ R → ∀ v, P.dag i z v =
        adjointAt H₀ 1 g (σ.adjoint (adjointAt H₀ 1 g⁻¹ v)))
    {a : Connection Λ S} {f : Isom.Frame A}
    (hread : Interprets A (rescale (-higgsFactor) u) R H₀ 1 σ.adjoint a f) :
    letI := hg.chartRing
    letI := hg.chartAlgebra
    ReadsVelocity U pr hg a f (fun i w => chernCoefficient P H₀ 1 c i w + -higgsPart P i w)
      (fun i w => -adjointPart P i w) := by
  let := hg.chartRing
  let := hg.chartAlgebra
  apply reads_of_interprets U pr hg hread
  intro i w hw s hs ht
  exact negative_frame_velocity U pr hg hu hj σ hR hc P hw
    (by rw [hφ]; simp [table,hw]) (hdag i w hw) hs ht

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end

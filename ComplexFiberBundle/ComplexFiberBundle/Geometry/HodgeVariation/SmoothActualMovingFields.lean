import ComplexFiberBundle.Geometry.HodgeVariation.ActualMovingFields
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothCTWRegularity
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
local notation "Πbase" => O.baseExpression k p N


variable {Y' D' α ν δ : Type*} [TopologicalSpace Y']
    [NormedAddCommGroup D'] [NormedSpace ℝ D']
    {A' : Atlas Y' D' X G ν} {C : Charts X (Fin 2 → ℝ) α}

local notation "U₀" => Coord (O.d k)
local notation "H₀" => LieCharts.dolbeaultCharts (LieCharts.ofComplex e L)

/-- From the original slice, its marking lifts and its local compact
multipliers, construct regular moving fields. The compact adjoint and
the Higgs coefficient use the same frame at each moving point. -/
theorem smooth_actual_moving_fields (ss : SemisimpleGroup G) (s : Isom.Cartan L K)
    (pr : OrbitDefect.Principal A' C H₀)
    (hp : N.plots (O.dom k) (p ∘ O.w k))
    (W : FramedAtlas A j H₀ u₀) (h₀ : fixedPair A H₀ 1 V u₀)
    {u : U₀ → FixedTensor κ D (Coord d)}
    (hu : ∀ᶠ y in 𝓝 0, fixedPair A H₀ 1 V (u y))
    (hs : ∀ l q, q ∈ (A.c l).target → ContDiffAt ℝ ∞
      (fun a : U₀ × D => (u a.1).Φ l a.2) (0,q))
    {jm : U₀ → CurveAtlas X δ} {v : U₀ → FixedTensor ν D' (Coord d)}
    (W' : ∀ y, FramedAtlas A' (jm y) H₀ (v y))
    (m : SliceMotion j U₀) (F : Family M₀ j)
    (a : U₀ → X ≃ₜ X) (f : U₀ → Y ≃ₜ Y') (R₀ : U₀ → Set Y')
    (hm : ∀ x, ContinuousAt (fun p : U₀ × X => m.α p.1 p.2) (0,x))
    (hl : ∀ᶠ y in 𝓝 0, m.α y = (a y).symm ∧
      (∀ p, A'.π (f y p) = a y (A.π p)) ∧
      (∀ p g, f y (A.R g p) = A'.R g (f y p)) ∧ Isom.tensor A A' (u y) (v y) (f y))
    (hv : ∀ᶠ y in 𝓝 0, FramedAtlas.CurveCompatible (jm y) C ∧ fixedPair A' H₀ 1 V (v y))
    (hc : ∀ᶠ y in 𝓝 0, movingConformal (jm y) (F.m (Πbase y - Πbase 0)))
    (hR : ∀ᶠ y in 𝓝 0, Isom.Reduction A' K (R₀ y))
    (hsm : ∀ i z, z ∈ (j.e i).target → ∃ g : U₀ × ℂ → G, Into H₀ g (0,z) ∧
      ∀ᶠ p in 𝓝 ((0:U₀),z), f p.1 (A.R (g p) (W.σ i p.2)) ∈ R₀ p.1) :
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    ∀ {J : AdjointFrames j (Coord (LieCharts.ofComplex e L).dim)}
      {Jm : ∀ y, AdjointFrames (jm y) (Coord (LieCharts.ofComplex e L).dim)}
      {P₀ : HiggsData J} (P' : ∀ y, HiggsData (Jm y)) (R : SliceValues P₀ σ r),
      CentralForm W u R.form →
      (∀ᶠ y in 𝓝 0, (P' y).H.a = (W' y).table ∧
        ∀ i z, z ∈ ((jm y).e i).target → ∀ h, A'.R h ((W' y).σ i z) ∈ R₀ y →
          ∀ w, (P' y).dag i z w = adjointAt H₀ 1 h (s.adjoint (adjointAt H₀ 1 h⁻¹ w))) →
      ∃ b t, SmoothField j 0 b ∧ SmoothAdjoint j 0 t ∧
        (∀ᶠ y in 𝓝 0, MovingRead (P' y) (F.m (Πbase y - Πbase 0)) (b y)
          (fun i z => t y i z (b y i z))) ∧
        (∀ i z, z ∈ (j.e i).target → ∀ᶠ p : U₀ × ℂ in 𝓝 (0,z),
          b p.1 i p.2 = ctwField R m F Πbase p.1 i p.2 ∧
          ∃ g : G, f p.1 (A.R g (W.σ i (m.localMap i p))) ∈ R₀ p.1 ∧
            ∀ w, t p.1 i p.2 w = adjointAt H₀ 1 g (s.adjoint (adjointAt H₀ 1 g⁻¹ w))) ∧
        (∀ y i z, movingInFrame (P' y) (F.m (Πbase y - Πbase 0)) i z (b y i z) (t y i z)) := by
  intro hg inst₁ inst₂ J Jm P₀ P' R hform hP
  obtain ⟨τ,hτ,hτ'⟩ := pullback_compact_field pr ss s W f R₀ hR
    (hl.mono (fun _ h => h.2.2.1)) hsm
  obtain ⟨ha,hd,_⟩ := smooth_ctw_marked_fields ss s hp W h₀ hu hs m F τ hτ' R hform
  have hP' : ∀ᶠ y in 𝓝 0, ∀ i z, z ∈ ((jm y).e i).target →
      (P' y).H.a i z = (W' y).φ i z ∧ ∀ h, A'.R h ((W' y).σ i z) ∈ R₀ y →
          ∀ w, (P' y).dag i z w = adjointAt H₀ 1 h (s.adjoint (adjointAt H₀ 1 h⁻¹ w)) := by
    filter_upwards [hP] with y hy
    intro i z hz
    refine ⟨?_,hy.2 i z hz⟩
    rw [hy.1,(W' y).table_eq hz]
  obtain ⟨b,t,_,_,hmov,hgerm,hall⟩ := marked_moving_read pr hg W W' m a f F Πbase
    τ R₀ s.adjoint hm hl hv hc hτ P' R hform ha.regular hd.regular hP'
  refine ⟨b,t,?_,?_,hmov,?_,hall⟩
  · intro i z hz l
    apply (ha i z hz l).congr_of_eventuallyEq
    filter_upwards [hgerm i z hz] with p hp
    exact congrArg l hp.1
  · intro v i z hz l
    apply (hd v i z hz l).congr_of_eventuallyEq
    filter_upwards [hgerm i z hz] with p hp
    exact congrArg l (congrArg (fun T : Coord d →ₛₗ[starRingEnd ℂ] Coord d => T v) hp.2)
  intro i z hz
  have h₁ : Tendsto Prod.fst (𝓝 ((0:U₀),z)) (𝓝 0) := continuousAt_fst
  have h₂ : Tendsto (m.localMap i) (𝓝 (0,z)) (𝓝 z) := by
    have h : ContinuousAt (m.localMap i) (0,z) := (m.sm i z hz).continuousAt
    have e := h.tendsto
    rw [m.base i z hz] at e
    exact e
  filter_upwards [hgerm i z hz,(h₁.prodMk_nhds h₂).eventually (hτ i z hz)] with p h h'
  refine ⟨h.1,?_⟩
  rw [h.2]
  exact h'

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end

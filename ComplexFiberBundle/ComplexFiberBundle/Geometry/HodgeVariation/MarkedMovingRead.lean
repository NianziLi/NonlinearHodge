import ComplexFiberBundle.Geometry.HodgeVariation.CompleteMovingFields
import ComplexFiberBundle.Geometry.HodgeVariation.CentralCTWField

noncomputable section
open Filter Set
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
open Dirichlet.Parametric BeltramiEnergy
open scoped Topology ContDiff ComplexConjugate
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P E S G ι κ η α Z F Q D ν δ U : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace Q] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {A : Atlas P E S G ι} {B : Atlas Q D S G ν}
    {C : Charts S (Fin 2 → ℝ) α} {H : Charts G Z η} {e : η}
    {j : CurveAtlas S κ} {u u₀ : FixedTensor ι E Z}
    {j' : CurveAtlas S δ} {v : FixedTensor ν D Z}
    [IsTopologicalGroup G] [FiniteDimensional ℂ Z]


variable {M E₀ : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {σ : U → E₀} {r : E₀ → (κ → ℂ → ℂ) × (κ → ℂ → Z) × (κ → ℂ → Z)}

/-- Read the actual moving harmonic tensors and preserve the original
marked fields jointly near each central point. The compact reduction is
the same subset in the two frame formulas. -/
theorem marked_moving_read (pr : Principal B C H) (hg : ComplexSemisimple H e)
    {jm : U → CurveAtlas S δ} {u : U → FixedTensor ι E Z} {v : U → FixedTensor ν D Z}
    (W : FramedAtlas A j H u₀) (V : ∀ y, FramedAtlas B (jm y) H (v y))
    (m : SliceMotion j U) (a : U → S ≃ₜ S) (f : U → P ≃ₜ Q)
    (F₀ : Family M j) (π : U → M)
    (τ : U → κ → ℂ → Z →ₛₗ[starRingEnd ℂ] Z) (R₀ : U → Set Q) (θ : Z → Z)
    (hm : ∀ x, ContinuousAt (fun p : U × S => m.α p.1 p.2) (0,x))
    (hl : ∀ᶠ y in 𝓝 0, m.α y = (a y).symm ∧
        (∀ p, B.π (f y p) = a y (A.π p)) ∧
        (∀ p g, f y (A.R g p) = B.R g (f y p)) ∧ Isom.tensor A B (u y) (v y) (f y))
    (hv : ∀ᶠ y in 𝓝 0, FramedAtlas.CurveCompatible (jm y) C ∧ fixedPair B H e F (v y))
    (hc : ∀ᶠ y in 𝓝 0, movingConformal (jm y) (F₀.m (π y - π 0)))
    (hτ : ∀ i z, z ∈ (j.e i).target → ∀ᶠ p : U × ℂ in 𝓝 (0,z),
      ∃ g : G, f p.1 (A.R g (W.σ i p.2)) ∈ R₀ p.1 ∧ ∀ w, τ p.1 i p.2 w =
        adjointAt H e g (θ (adjointAt H e g⁻¹ w))) :
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    ∀ {J : AdjointFrames j Z} {Jm : ∀ y, AdjointFrames (jm y) Z}
      {P₀ : HiggsData J} (P' : ∀ y, HiggsData (Jm y)) (R : SliceValues P₀ σ r),
      CentralForm W u R.form →
      RegularField j 0 (ctwField R m F₀ π) →
      RegularAdjoint j 0 (ctwAdjoint (L:=Z) m τ) →
      (∀ᶠ y in 𝓝 0, ∀ k z, z ∈ ((jm y).e k).target →
        (P' y).H.a k z = (V y).φ k z ∧
        ∀ h, B.R h ((V y).σ k z) ∈ R₀ y → ∀ w, (P' y).dag k z w =
          adjointAt H e h (θ (adjointAt H e h⁻¹ w))) →
      ∃ b d, RegularField j 0 b ∧ RegularAdjoint j 0 d ∧
        (∀ᶠ y in 𝓝 0, MovingRead (P' y) (F₀.m (π y - π 0)) (b y)
          (fun i z => d y i z (b y i z))) ∧
        (∀ i z, z ∈ (j.e i).target → ∀ᶠ p : U × ℂ in 𝓝 (0,z),
          b p.1 i p.2 = ctwField R m F₀ π p.1 i p.2 ∧
          d p.1 i p.2 = ctwAdjoint (L:=Z) m τ p.1 i p.2) ∧
        (∀ y i z, movingInFrame (P' y) (F₀.m (π y - π 0)) i z (b y i z) (d y i z)) := by
  intro inst₁ inst₂ J Jm P₀ P' R hform hr hd hP
  refine complete_moving_fields P' (fun y => F₀.m (π y - π 0)) hr hd hc ?_
  intro i z hz
  have hx : ContDiffAt ℝ 1 (m.localMap i) (0,z) := (m.sm i z hz).of_le (by simp)
  have ht : Tendsto (m.localMap i) (𝓝 (0,z)) (𝓝 z) := by
    have e := hx.continuousAt.tendsto
    rw [m.base i z hz] at e
    exact e
  have hfst : Tendsto Prod.fst (𝓝 ((0:U),z)) (𝓝 0) := continuousAt_fst
  have hsnd : Tendsto Prod.snd (𝓝 ((0:U),z)) (𝓝 z) := continuousAt_snd
  have hpair := hfst.prodMk_nhds ht
  have hnear : ∀ᶠ p : U × ℂ in 𝓝 (0,z), m.α p.1 ((j.e i).symm p.2) ∈ (j.e i).source := by
    have hf := hfst.prodMk_nhds (((j.e i).continuousAt_symm hz).tendsto.comp hsnd)
    have hs : m.α 0 ((j.e i).symm z) ∈ (j.e i).source := by
      rw [m.init]
      exact (j.e i).map_target hz
    exact hf.eventually ((hm _).eventually ((j.e i).open_source.eventually_mem hs))
  filter_upwards [hfst.eventually hl,hfst.eventually hv,hfst.eventually hc,hfst.eventually hP,
    hpair.eventually (hform i z hz),hpair.eventually (hτ i z hz),
    hsnd.eventually ((j.e i).open_target.eventually_mem hz),
    ht.eventually ((j.e i).open_target.eventually_mem hz),hx.eventually (by simp),
    hnear.eventually_nhds] with p hl' hv' hc' hP' hform' hτ' hp hy hx' hn
  obtain ⟨k,hk⟩ := (jm p.1).cover ((j.e i).symm p.2)
  let ζ := fun w => (jm p.1).e k ((j.e i).symm w)
  have hζ := (hc' i p.2 hp k hk).1
  have hζt : ζ p.2 ∈ ((jm p.1).e k).target := ((jm p.1).e k).map_source hk
  have hinc : Tendsto (fun w : ℂ => (p.1,w)) (𝓝 p.2) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hrev : ∀ᶠ w in 𝓝 p.2, a p.1 ((j.e i).symm (m.localMap i (p.1,w))) =
      (j.e i).symm w := by
    filter_upwards [hinc.eventually hn] with w hw
    unfold SliceMotion.localMap
    rw [(j.e i).left_inv hw,hl'.1,Homeomorph.apply_symm_apply]
  have he : ζ =ᶠ[𝓝 p.2] fun w =>
      (jm p.1).e k (a p.1 ((j.e i).symm (m.localMap i (p.1,w)))) :=
    hrev.mono fun _ h => congrArg ((jm p.1).e k) h.symm
  have ha : a p.1 ((j.e i).symm (m.localMap i (p.1,p.2))) ∈ ((jm p.1).e k).source := by
    rw [hrev.self_of_nhds]
    exact hk
  have hP₁ := hP' k _ hζt
  obtain ⟨T,hT,ha',_,hd'⟩ := moving_signed_fields pr hg hv'.1 hv'.2 (V p.1) W m
    (i:=i) (k:=k) (z:=p.2) (y:=p.1) (a:=a p.1) (f:=f p.1) (ζ:=ζ)
    hl'.2.1 hl'.2.2.2 he hζ hy hζt (hx'.differentiableAt (by simp)) ha hl'.2.2.1
    F₀ π τ (R₀ p.1) θ hτ' (P':=P' p.1) R hform' hP₁.1 hP₁.2
  exact ⟨k,hk,T,hT,ha',hd'⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end

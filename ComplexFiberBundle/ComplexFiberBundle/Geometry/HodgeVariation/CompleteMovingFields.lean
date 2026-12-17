import ComplexFiberBundle.Geometry.HodgeVariation.MovingSignedFields
import ComplexFiberBundle.Geometry.HodgeVariation.MixedFrameRates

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


open OrbitDefect.Marked
variable {X ι κ L U : Type*} [TopologicalSpace X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {j : CurveAtlas X ι}
    {j' : CurveAtlas X κ} {J' : AdjointFrames j' L}

def movingInFrame (P' : HiggsData J') (m : BeltramiRep j) (i : ι) (z : ℂ)
    (a : L) (d : L →ₛₗ[starRingEnd ℂ] L) : Prop :=
  ∃ k : κ, (j.e i).symm z ∈ (j'.e k).source ∧
    let ζ := fun w => j'.e k ((j.e i).symm w)
    let μ := fun w => higgsFactor * m.v i w
    let q := movingDz ζ μ z • P'.H.a k (ζ z)
    ∃ R : L ≃ₗ[ℂ] L, (∀ x y, R ⁅x,y⁆ = ⁅R x,R y⁆) ∧
      a = R q ∧ ∀ v, d (R v) = R (P'.dag k (ζ z) v)

/-- The moving curve charts express the prescribed Beltrami structure. -/
def movingConformal (j' : CurveAtlas X κ) (m : BeltramiRep j) : Prop :=
  ∀ i z, z ∈ (j.e i).target → ∀ k, (j.e i).symm z ∈ (j'.e k).source →
    let ζ := fun w => j'.e k ((j.e i).symm w)
    let μ := higgsFactor * m.v i z
    DifferentiableAt ℝ ζ z ∧ ‖μ‖ < 1 ∧
      fderiv ℝ ζ z (structureAt μ 1) = Complex.I * fderiv ℝ ζ z 1

theorem movingInFrame.read {P' : HiggsData J'} {m : BeltramiRep j}
    {a : ι → ℂ → L} {d : ι → ℂ → L →ₛₗ[starRingEnd ℂ] L}
    (hc : movingConformal j' m)
    (h : ∀ i z, movingInFrame P' m i z (a i z) (d i z)) :
    MovingRead P' m a (fun i z => d i z (a i z)) := by
  intro i z hz
  obtain ⟨k,hk,T,hT,hb,hd⟩ := h i z
  let ζ := fun w => j'.e k ((j.e i).symm w)
  let μ := fun w => higgsFactor * m.v i w
  have hnear : ∀ᶠ w in 𝓝 z, ScalarBar ζ w (μ w * movingDz ζ μ w) ∧
      ScalarBar (fun y => conj (ζ y)) w (conj (movingDz ζ μ w)) := by
    filter_upwards [(j.e i).open_target.eventually_mem hz,
      ((j.e i).continuousAt_symm hz).eventually ((j'.e k).open_source.eventually_mem hk)] with w hw he
    have hh := hc i w hw k he
    exact movingDz_bar (ζ:=ζ) (μ:=μ) hh.1 hh.2.1 hh.2.2
  refine ⟨k,hk,movingDz ζ μ,hnear.mono fun _ hh => hh.1,hnear.mono fun _ hh => hh.2,
    T,hT,hb,?_⟩
  exact (congrArg (d i z) hb).trans (hd _)

/-- A central chart need not be invariant under all small motions.
Use the genuine moving frames off that chart while retaining the full
germ at every point of the central slice. -/
theorem complete_moving_fields {atlas : U → CurveAtlas X κ}
    {Jm : ∀ y, AdjointFrames (atlas y) L}
    (P : ∀ y, HiggsData (Jm y)) (μ : U → BeltramiRep j)
    {a : U → ι → ℂ → L} {d : U → ι → ℂ → L →ₛₗ[starRingEnd ℂ] L}
    (ha : RegularField j 0 a) (hd : RegularAdjoint j 0 d)
    (hc : ∀ᶠ y in 𝓝 0, movingConformal (atlas y) (μ y))
    (hr : ∀ i z, z ∈ (j.e i).target → ∀ᶠ p : U × ℂ in 𝓝 (0,z),
      movingInFrame (P p.1) (μ p.1) i p.2 (a p.1 i p.2) (d p.1 i p.2)) :
    ∃ b t, RegularField j 0 b ∧ RegularAdjoint j 0 t ∧
      (∀ᶠ y in 𝓝 0, MovingRead (P y) (μ y) (b y) (fun i z => t y i z (b y i z))) ∧
      (∀ i z, z ∈ (j.e i).target → ∀ᶠ p : U × ℂ in 𝓝 (0,z),
        b p.1 i p.2 = a p.1 i p.2 ∧ t p.1 i p.2 = d p.1 i p.2) ∧
      (∀ y i z, movingInFrame (P y) (μ y) i z (b y i z) (t y i z)) := by
  classical
  have h : ∀ y i z, ∃ b t, movingInFrame (P y) (μ y) i z b t ∧
      (movingInFrame (P y) (μ y) i z (a y i z) (d y i z) → b = a y i z ∧ t = d y i z) := by
    intro y i z
    by_cases he : movingInFrame (P y) (μ y) i z (a y i z) (d y i z)
    · exact ⟨_,_,he,fun _ => ⟨rfl,rfl⟩⟩
    obtain ⟨k,hk⟩ := (atlas y).cover ((j.e i).symm z)
    let ζ := fun w => (atlas y).e k ((j.e i).symm w)
    let q := movingDz ζ (fun w => higgsFactor * (μ y).v i w) z • (P y).H.a k (ζ z)
    refine ⟨q,((P y).dag k (ζ z)).toLinearMap,⟨k,hk,LinearEquiv.refl ℂ L,?_,rfl,?_⟩,
      fun h' => (he h').elim⟩
    · exact fun _ _ => rfl
    · exact fun _ => rfl
  choose b t hread he using h
  have hag : ∀ i z, z ∈ (j.e i).target → ∀ᶠ p : U × ℂ in 𝓝 (0,z),
      b p.1 i p.2 = a p.1 i p.2 ∧ t p.1 i p.2 = d p.1 i p.2 :=
    fun i z hz => (hr i z hz).mono fun p hp => he p.1 i p.2 hp
  refine ⟨b,t,?_,?_,hc.mono (fun y hy => movingInFrame.read hy (hread y)),hag,hread⟩
  · intro i z hz l
    exact (ha i z hz l).congr_of_eventuallyEq ((hag i z hz).mono fun _ h' => congrArg l h'.1)
  · intro v i z hz l
    exact (hd v i z hz l).congr_of_eventuallyEq
      ((hag i z hz).mono fun _ h' => congrArg (fun q : L →ₛₗ[starRingEnd ℂ] L => l (q v)) h'.2)

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end

import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalHiggsTransition

noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
open TensorJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


namespace Coordinates
open ProductChart

variable {m : ℕ} {κ : Type*} {M : Charts S (Fin 2 → ℝ) κ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set (Fin m → ℂ)} {b : Fin m → ℂ}
    {K : ν → (Fin m → ℂ) × (ℂ × Z) → (Fin m → ℂ) →L[ℝ] (ℂ × Z)}
    {R : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] (ℂ × Z)}
    {θ : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] Z}
    (C : Coordinates A H e D) (pr : Principal A M H) (hg : ComplexSemisimple H e)
    (h : HolomorphicPair A F U K R θ)
    (ha : HolomorphicAction F A H U K R θ) (hp : PrincipalHiggs A H e U θ)
    (hb : b ∈ U) (hn : C.Normal P (fixedTensorAt R θ b))


variable (hf : C.UnitFrames)

open scoped Classical in
private def restrictCoeff (j : CurveAtlas S ι) (u : ι → ℂ → L) (i : ι) (z : ℂ) :=
  if z ∈ (j.e i).target then u i z else 0

omit [LieAlgebra ℂ L] [FiniteDimensional ℂ L] in
private theorem at_target (u : ι → ℂ → L) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    restrictCoeff j u i z = u i z := by simp [restrictCoeff,hz]

omit [FiniteDimensional ℂ L] in
private theorem lift_off {u : ι → ℂ → L} {i : ι} {z : ℂ} {y : L}
    (hz : z ∈ (j.e i).target) (hd : DbarAt (u i) z y) :
    DbarAt (restrictCoeff j u i) z y := by
  intro ℓ
  obtain ⟨T,hT,hI⟩ := hd ℓ
  refine ⟨T,hT.congr_of_eventuallyEq ?_,hI⟩
  filter_upwards [(j.e i).open_target.eventually_mem hz] with w hw
  exact congrArg ℓ (at_target u i w hw)

omit [IsTopologicalGroup G] [FiniteDimensional ℂ L] in
private theorem smooth_extend {u : ι → ℂ → Z} {i : ι} {z : ℂ}
    (hz : z ∈ (j.e i).target) (hd : ContDiffAt ℝ ∞ (u i) z) (ℓ : L →ₗ[ℂ] ℂ) :
    ContDiffAt ℝ ∞ (fun w => ℓ (restrictCoeff j (fun a t => C.τ (u a t)) i w)) z := by
  have hh := ((C.functional ℓ).restrictScalars ℝ).contDiff (n := ∞)
  apply (hh.contDiffAt.comp z hd).congr_of_eventuallyEq
  filter_upwards [(j.e i).open_target.eventually_mem hz] with w hw
  rw [at_target _ _ _ hw]
  rfl

omit [FiniteDimensional ℂ L] in
include pr hg h ha hp hb hn hf in
/-- In unit-section coordinates the actual derivative of a smooth
principal family with holomorphic total structure gives a global
solution of the frame deformation equations. -/
theorem deformation (v : Fin m → ℂ) :
    ∃ a : FrameDeformation P D, C.Reads P (speed A R θ b v) a := by
  let W := C.readJ R b v
  let B := fun i z => C.τ (W i z).2
  let f := C.readΦ P R θ b v
  let p := fun i z => C.τ (f i z)
  let μ : BeltramiRep j := {
    v := fun i z => (W i z).1
    smooth := fun i z hz => (C.readJ_smooth h hb v i z hz).fst
    law := fun i k x hi hk => (C.readJ_change pr hg h ha hp hb hn hf v i k x hi hk).1 }
  let B' : FrameTerm D (beltramiSymbol μ) := {
    val := restrictCoeff j B
    off := by intro i z hz; simp [restrictCoeff,hz]
    smooth := fun i z hz => C.smooth_extend (u := fun i z => (W i z).2) hz
      (C.readJ_smooth h hb v i z hz).snd
    law := by
      intro i k x hi hk
      rw [at_target B _ _ ((j.e i).map_source hi),at_target B _ _ ((j.e k).map_source hk)]
      exact (C.readJ_change pr hg h ha hp hb hn hf v i k x hi hk).2 }
  let ψ : forms J id := ⟨restrictCoeff j p,by
    refine ⟨?_,?_,?_⟩
    · intro i z hz
      simp [restrictCoeff,hz]
    · exact fun i z hz => C.smooth_extend (u := f) hz
        (C.coefficient_smooth hg h hb hn v i z hz).2
    · intro i k x hi hk
      rw [at_target p _ _ ((j.e i).map_source hi),at_target p _ _ ((j.e k).map_source hk)]
      exact C.readPhi_change pr hg h ha hp hb hn hf v i k x hi hk⟩
  have eq : FrameEquation P μ B'.val ψ := by
    intro i z hz
    obtain ⟨d,hd,he⟩ := (C.velocity_equation pr hg h ha hp hb hn hf v i z hz).2
    refine ⟨d,hd,?_⟩
    change DbarAt (restrictCoeff j p i) z (⁅higgsPart P i z,restrictCoeff j B i z⁆ + d)
    rw [at_target B i z hz]
    exact lift_off (u := p) hz he
  refine ⟨⟨μ,B',ψ,eq⟩,?_⟩
  intro i z hz r
  refine ⟨rfl,(at_target B i z hz).symm,?_⟩
  intro t
  change C.τ (variation (θ (C.idx i)) b v (axis H e z) (t,0)) =
    t • restrictCoeff j p i z + star t • ((W i z).1 • higgsPart P i z)
  rw [at_target p i z hz]
  exact ((C.velocity_equation pr hg h ha hp hb hn hf v i z hz).1 t 0).2

end Coordinates

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end

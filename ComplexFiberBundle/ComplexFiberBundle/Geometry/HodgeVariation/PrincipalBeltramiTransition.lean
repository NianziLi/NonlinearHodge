import ComplexFiberBundle.Geometry.HodgeVariation.VelocityTransition
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameVelocity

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

omit [FiniteDimensional ℂ Z] [FiniteDimensional ℂ L] in
include pr hg h ha hp hb hn hf in
theorem readJ_change (v : Fin m → ℂ) (i k : ι) (x : S)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    let W := C.readJ R b v
    j.jac i k x * (W i (j.e i x)).1 = star (j.jac i k x) * (W k (j.e k x)).1 ∧
    C.τ (W i (j.e i x)).2 = star (j.jac i k x) • J.g i k x (C.τ (W k (j.e k x)).2) +
      (W i (j.e i x)).1 • D.delta i k x := by
  intro W
  obtain ⟨g,ht,hy,hq,_,hd⟩ := C.switch_derivative hg i k x hi hk
  let T := fderiv ℝ (switchChart A (C.idx i) (C.idx k) g) (axis H e (j.e k x))
  let d := j.jac i k x
  let U := (d,(0 : Z))
  have hx := C.mem k _ ((j.e k).map_source hk)
  have he := (recentered h hp hb hx ht hy v U).1
  have h₀ : (T U).1 = 1 := (hd U).1.trans (jac_chain i k x hi hk)
  have h₁ := (C.components pr hg h ha hp hb hn hf v k _ ((j.e k).map_source hk) d 0).1
  have h₂ := (C.components pr hg h ha hp hb hn hf v i _ ((j.e i).map_source hi)
    (T U).1 (T U).2).1
  rw [h₀,star_one,one_smul] at h₂
  have h₂' : variation (R (C.idx i)) b v (axis H e (j.e i x)) (T U) = W i (j.e i x) := by
    have hu : T U = (1,(T U).2) := Prod.ext h₀ rfl
    rw [hu]
    exact h₂
  have ht' : T (star d • W k (j.e k x)) = W i (j.e i x) := by
    change T (variation (R (C.idx k)) b v (axis H e (j.e k x)) (d,0)) =
      variation (R (C.idx i)) b v (switchChart A (C.idx i) (C.idx k) g
        (axis H e (j.e k x))) (T U) at he
    rw [hq,h₁,h₂'] at he
    exact he
  obtain ⟨hu,hv⟩ := hd (star d • W k (j.e k x))
  change (T _).1 = _ at hu
  change C.τ (T _).2 = _ + (T _).1 • _ at hv
  rw [ht',Prod.smul_fst,smul_eq_mul] at hu
  rw [ht',Prod.smul_snd,map_smul,map_smul] at hv
  refine ⟨?_,hv⟩
  change d * (W i _).1 = _
  rw [hu,← mul_assoc,show d * j.jac k i x = 1 from jac_chain k i x hk hi,one_mul]

end Coordinates

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end

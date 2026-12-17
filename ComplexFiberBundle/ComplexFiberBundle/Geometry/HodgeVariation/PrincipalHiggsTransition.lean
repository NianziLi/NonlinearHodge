import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalBeltramiTransition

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

omit [FiniteDimensional ℂ L] in
private theorem determine {a b c d : L}
    (h : ∀ z : ℂ, z • a + (star z) • b = z • c + (star z) • d) : a = c := by
  have h₁ := h 1
  rw [star_one,one_smul,one_smul,one_smul,one_smul] at h₁
  have h₂ := h Complex.I
  have hi : star Complex.I = -Complex.I := Complex.conj_I
  rw [hi,neg_smul,neg_smul,← sub_eq_add_neg,← sub_eq_add_neg,
    ← smul_sub,← smul_sub] at h₂
  have h₃ := smul_right_injective L Complex.I_ne_zero h₂
  have h₄ : (2 : ℂ) • a = (2 : ℂ) • c := by
    rw [two_smul,two_smul]
    calc
      a + a = a + b + (a - b) := by abel
      _ = c + d + (c - d) := by rw [h₁,h₃]
      _ = c + c := by abel
  exact smul_right_injective L two_ne_zero h₄

omit [FiniteDimensional ℂ L] in
include pr hg h ha hp hb hn hf in
theorem readPhi_change (v : Fin m → ℂ) (i k : ι) (x : S)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    C.τ (C.readΦ P R θ b v i (j.e i x)) =
      j.jac i k x • J.g i k x (C.τ (C.readΦ P R θ b v k (j.e k x))) := by
  obtain ⟨g,ht,hy,hq,hg',hd⟩ := C.switch_derivative hg i k x hi hk
  let T := fderiv ℝ (switchChart A (C.idx i) (C.idx k) g) (axis H e (j.e k x))
  let d := j.jac i k x
  let F := fun s => (C.readJ R b v s (j.e s x)).1 • higgsPart P s (j.e s x)
  apply determine (b := F i) (d := (star d) • J.g i k x (F k))
  intro t
  let u := (d * t,(0 : Z))
  have hx := C.mem k _ ((j.e k).map_source hk)
  have he := (recentered h hp hb hx ht hy v u).2
  have h₀ : (T u).1 = t := by
    rw [(show (T u).1 = j.jac k i x * (j.jac i k x * t) from (hd u).1),
      ← mul_assoc,jac_chain i k x hi hk,one_mul]
  have hu : T u = (t,(T u).2) := Prod.ext h₀ rfl
  have hh : C.τ (variation (θ (C.idx i)) b v (axis H e (j.e i x)) (t,(T u).2)) =
      J.g i k x (C.τ (variation (θ (C.idx k)) b v (axis H e (j.e k x)) (d * t,0))) := by
    rw [← hu,← hq,← hg']
    exact congrArg C.τ he
  have e₁ := (C.velocity_equation pr hg h ha hp hb hn hf v i _ ((j.e i).map_source hi)).1
  have e₂ := (C.velocity_equation pr hg h ha hp hb hn hf v k _ ((j.e k).map_source hk)).1
  rw [(e₁ t (T u).2).2,(e₂ (d * t) 0).2,map_add,map_smul,map_smul,star_mul,
    mul_smul,mul_smul,smul_comm d t] at hh
  exact hh

end Coordinates

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end

import ComplexFiberBundle.Geometry.HodgeVariation.FrameCarriesReflect
import ComplexFiberBundle.Geometry.HodgeVariation.AxisReconstruction
noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential.UnitSection
open TensorJet FramedJet CompactJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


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

    (hb : b ∈ U) {φ : ι → ℂ → Z}
    (i : ι) {z : ℂ} (hz : z ∈ (j.e i).target)


omit [FiniteDimensional ℂ L] [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [Group G] [TopologicalSpace G] in
theorem change_injective {i k : ν} {x : ℂ × Z} (hx : x ∈ (A.c i).target)
    (hy : (A.c i).symm x ∈ (A.c k).source) :
    Function.Injective (fderiv ℝ ((A.c k) ∘ (A.c i).symm) x) := by
  have h : FrameAtlas.Compatible A A.c := by
    have ha (a i : ν) (p : Q) (hi : p ∈ (A.c i).source) (ha : p ∈ (A.c a).source) :=
      A.change i a (A.c i p) ((A.c i).map_source hi) (by rw [(A.c i).left_inv hi]; exact ha)
    exact ⟨ha,fun a i p hi ha' => ha i a p ha' hi⟩
  have h' := FrameAtlas.forward_injective (B := A) h i k ((A.c i).symm x)
    ((A.c i).map_target hx) hy
  rwa [(A.c i).right_inv hx] at h'

omit [FiniteDimensional ℂ Z] [FiniteDimensional ℂ L] [IsTopologicalGroup G] [Group G] [TopologicalSpace G] in
include h in
theorem equal_in_chart {i k : ν} {x : ℂ × Z} (hx : x ∈ (A.c i).target)
    (hy : (A.c i).symm x ∈ (A.c k).source) {t u : Base m} (ht : t ∈ U) (hu : u ∈ U)
    (he : R k (t,A.c k ((A.c i).symm x)) = R k (u,A.c k ((A.c i).symm x)) ∧
      θ k (t,A.c k ((A.c i).symm x)) = θ k (u,A.c k ((A.c i).symm x))) :
    R i (t,x) = R i (u,x) ∧ θ i (t,x) = θ i (u,x) := by
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    apply change_injective hx hy
    have ht' := congrArg Prod.snd (h.transition t ht i k x hx hy (0,v))
    have hu' := congrArg Prod.snd (h.transition u hu i k x hx hy (0,v))
    simp only [total,tangentChange,map_zero,zero_add,he.1] at ht' hu'
    exact ht'.trans hu'.symm
  · apply ContinuousLinearMap.ext
    intro v
    rw [h.formOverlap t ht i k x hx hy v,h.formOverlap u hu i k x hx hy v,he.2]

omit [FiniteDimensional ℂ Z] [FiniteDimensional ℂ L] [IsTopologicalGroup G] in
include h hp in
theorem equal_from_sections {t u : Base m} (ht : t ∈ U) (hu : u ∈ U)
    (hs : ∀ s : S, ∃ (k : ν) (y : ℂ × Z), y ∈ (A.c k).target ∧
      A.π ((A.c k).symm y) = s ∧ R k (t,y) = R k (u,y) ∧ θ k (t,y) = θ k (u,y)) :
    ∀ i x, x ∈ (A.c i).target → R i (t,x) = R i (u,x) ∧ θ i (t,x) = θ i (u,x) := by
  intro i x hx
  obtain ⟨k,y,hy,he,hr,hθ⟩ := hs (A.π ((A.c i).symm x))
  obtain ⟨g,hg⟩ := (A.fibers _ _).mp he
  have hy' : y ∈ (A.c (A.tr k g)).target := by rwa [A.tr_target]
  have he' : (A.c (A.tr k g)).symm y = (A.c i).symm x := (A.tr_inv k g y hy).trans hg
  have hi : (A.c i).symm x ∈ (A.c (A.tr k g)).source :=
    he' ▸ (A.c (A.tr k g)).map_target hy'
  apply equal_in_chart h hx hi ht hu
  rw [← he',(A.c (A.tr k g)).right_inv hy']
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    have ht' := congrArg Prod.snd (h.rightHolomorphic t ht k g y hy (0,v))
    have hu' := congrArg Prod.snd (h.rightHolomorphic u hu k g y hy (0,v))
    simp only [total,map_zero,zero_add,hr] at ht' hu'
    exact ht'.trans hu'.symm
  · apply ContinuousLinearMap.ext
    intro v
    rw [(hp t ht k y hy).2 g v,(hp u hu k y hy).2 g v,hθ]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential.UnitSection
end

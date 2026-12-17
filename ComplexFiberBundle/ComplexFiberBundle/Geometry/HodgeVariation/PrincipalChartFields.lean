import ComplexFiberBundle.Geometry.HodgeVariation.SmoothPrincipalLog
import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalSobolevVelocity
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameVelocity

noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential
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
    (hb : b ∈ U) (hn : C.Normal P (fixedTensorAt R θ b))


variable (hf : C.UnitFrames) (i : ι) {z : ℂ} (hz : z ∈ (j.e i).target)


abbrev Base (m : ℕ) := Fin m → ℂ

def chartJ (R : ν → Base m × (ℂ × Z) → (ℂ × Z) →L[ℝ] (ℂ × Z))
    (i : ι) (t : Base m) (z : ℂ) :=
  R (C.idx i) (t,axis H e z)

def chartForm (θ : ν → Base m × (ℂ × Z) → (ℂ × Z) →L[ℝ] Z)
    (i : ι) (t : Base m) (z : ℂ) :=
  θ (C.idx i) (t,axis H e z)

def UnitDomain (R : ν → Base m × (ℂ × Z) → (ℂ × Z) →L[ℝ] (ℂ × Z))
    (b : Base m) (i : ι) (t : Base m) (z : ℂ) : Prop :=
  IsUnit (factor (chartJ C R i b z) (chartJ C R i t z))

def coord (R : ν → Base m × (ℂ × Z) → (ℂ × Z) →L[ℝ] (ℂ × Z))
    (θ : ν → Base m × (ℂ × Z) → (ℂ × Z) →L[ℝ] Z)
    (b : Base m) (i : ι) (p : Base m × ℂ) :=
  let j := chartJ C R i b p.2
  let k := chartJ C R i p.1 p.2
  let φ := chartForm C θ i b p.2
  let ψ₁ := chartForm C θ i p.1 p.2
  (logJ j k (1,0),logForm j k φ ψ₁ (1,0))

omit [FiniteDimensional ℂ Z] [FiniteDimensional ℂ L] [IsTopologicalGroup G] in
include h hz in
theorem smooth_at {t : Base m} (ht : t ∈ U) :
    ContDiffAt ℝ ∞ (fun q : Base m × ℂ => chartJ C R i q.1 q.2) (t,z) ∧
    ContDiffAt ℝ ∞ (fun q : Base m × ℂ => chartForm C θ i q.1 q.2) (t,z) := by
  have ha : ContDiffAt ℝ ∞ (fun q : Base m × ℂ => (q.1,axis H e q.2)) (t,z) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)
  obtain ⟨h₁,h₂⟩ := (h.smooth t ht _ _ (C.mem i z hz)).2
  exact ⟨h₁.comp (t,z) ha,h₂.comp (t,z) ha⟩

omit [FiniteDimensional ℂ L] [IsTopologicalGroup G] in
include h hb hz in
theorem open_unit {t : Base m} (ht : t ∈ U) (hu : UnitDomain C R b i t z) :
    ∀ᶠ p : Base m × ℂ in 𝓝 (t,z), UnitDomain C R b i p.1 p.2 := by
  let _ : CompleteSpace Z := FiniteDimensional.completeSpace ℂ Z
  have hg : ContDiffAt ℝ ∞ (fun q : Base m × ℂ => (b,q.2)) (t,z) :=
    contDiffAt_const.prodMk contDiffAt_snd
  have hj := (smooth_at C h i hz hb).1.comp (t,z) hg
  have hk := (smooth_at C h i hz ht).1
  exact (smooth_factor hj hk).continuousAt.eventually (Units.isOpen.eventually_mem hu)

omit [FiniteDimensional ℂ L] [IsTopologicalGroup G] in
include h hb hz in
theorem smooth_coord {t : Base m} (ht : t ∈ U) (hu : UnitDomain C R b i t z) :
    ContDiffAt ℝ ∞ (coord C R θ b i) (t,z) := by
  let _ : CompleteSpace Z := FiniteDimensional.completeSpace ℂ Z
  have hg : ContDiffAt ℝ ∞ (fun q : Base m × ℂ => (b,q.2)) (t,z) :=
    contDiffAt_const.prodMk contDiffAt_snd
  obtain ⟨h₁,h₂⟩ := smooth_at C h i hz hb
  obtain ⟨h₃,h₄⟩ := smooth_at C h i hz ht
  have hj := h₁.comp (t,z) hg
  have hp := h₂.comp (t,z) hg
  exact ((smooth_logJ hj h₃ hu).clm_apply (contDiffAt_const (c := ((1 : ℂ),(0 : Z))))).prodMk
    ((smooth_logForm hj h₃ hp h₄).clm_apply contDiffAt_const)

omit [FiniteDimensional ℂ L] [IsTopologicalGroup G] in
include h hb in
theorem uniform_unit {W : Set ℂ} (hw : IsCompact W) (hs : W ⊆ (j.e i).target) :
    ∃ V : Set (Base m), b ∈ V ∧ IsOpen V ∧ V ⊆ U ∧
      ∀ t ∈ V, ∀ z ∈ W, UnitDomain C R b i t z := by
  have he : ∀ᶠ t in 𝓝 b, ∀ z ∈ W, UnitDomain C R b i t z := by
    refine hw.eventually_forall_of_forall_eventually (P := UnitDomain C R b i) fun y hy => ?_
    have hj : ∀ u, chartJ C R i b y (chartJ C R i b y u) = -u :=
      fun u => (laws h hb (C.mem i _ (hs hy)) u).1
    apply open_unit C h hb i (hs hy) hb
    unfold UnitDomain
    rw [factor_center hj]
    exact isUnit_one
  obtain ⟨V,hv,ho,hm⟩ := mem_nhds_iff.mp (he.and (h.op.eventually_mem hb))
  exact ⟨V,hm,ho,fun _ ht => (hv ht).2,fun _ ht => (hv ht).1⟩

omit [FiniteDimensional ℂ Z] [FiniteDimensional ℂ L] [IsTopologicalGroup G] in
include h hb hz in
theorem coordinates {t : Base m} (ht : t ∈ U) (hu : UnitDomain C R b i t z) :
    let j := chartJ C R i b z
    let k := chartJ C R i t z
    let φ := chartForm C θ i b z
    let ψ₁ := chartForm C θ i t z
    let M := logJ j k
    let ψ := logForm j k φ ψ₁
    IsUnit (plus j M) ∧ (∀ u, M (j u) = -j (M u)) ∧
    (∀ u, ψ (j u) = Complex.I • ψ u) ∧
    expJ j M = k ∧ expForm j M φ ψ = ψ₁ := by
  intro j k φ ψ₁ M ψ
  have hj : ∀ u, j (j u) = -u := fun u => (laws h hb (C.mem i z hz) u).1
  have hk : ∀ u, k (k u) = -u := fun u => (laws h ht (C.mem i z hz) u).1
  have hp : ∀ u, φ (j u) = Complex.I • φ u := fun u => (laws h hb (C.mem i z hz) u).2
  have hw : ∀ u, ψ₁ (k u) = Complex.I • ψ₁ u := fun u => (laws h ht (C.mem i z hz) u).2
  exact ⟨plus_unit hj hk hu,anti_log hj hk hu,type_log hj hk hp hw,
    exp_logJ hj hk hu,exp_logForm hj hk hu⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential
end

import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalChartSobolev

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {P E S G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [TopologicalSpace S]

theorem smooth_flow_near {A : Atlas P E S G ι} {X : ι → E → E} {r : ℝ}
    {ψ : ℝ → P → P} {φ : ℝ → S → S} (h : BundleFlow A X r ψ φ)
    {i : ι} {x : E} (hx : x ∈ (A.c i).target) :
    ∀ᶠ p in 𝓝 ((0 : ℝ),x), ContDiffAt ℝ ∞ (inChart A ψ i) p := by
  obtain ⟨j,D,F,hj,hd,H,coords⟩ := h.smooth ((A.c i).symm x)
  let γ := fun q : ℝ × E => (q.1,A.c j ((A.c i).symm q.2))
  have near : ContinuousAt (fun q : ℝ × E => (A.c i).symm q.2) (0,x) :=
    ((A.c i).symm.continuousAt hx).comp (f := Prod.snd) continuousAt_snd
  have hg : ContinuousAt γ (0,x) :=
    continuousAt_fst.prodMk (((A.c j).continuousAt hj).comp (f := fun q : ℝ × E => (A.c i).symm q.2) near)
  have h₀ : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr h.pos,h.pos⟩
  have hγ := hg.eventually ((isOpen_Ioo.prod H.op).eventually_mem
    (show γ (0,x) ∈ Ioo (-r) r ×ˢ D from ⟨h₀,hd⟩))
  have hj' := near.eventually ((A.c j).open_source.eventually_mem hj)
  have he : inChart A ψ i =ᶠ[𝓝 (0,x)] ((A.c i) ∘ (A.c j).symm) ∘ (F ∘ γ) := by
    filter_upwards [hγ,hj'] with q hq hq'
    have eq := (coords q.1 hq.1 (A.c j ((A.c i).symm q.2)) hq.2).1
    rw [(A.c j).left_inv hq'] at eq
    exact congrArg (A.c i) eq
  have hf : ContinuousAt (F ∘ γ) (0,x) :=
    (H.sm.continuousOn.continuousAt ((isOpen_Ioo.prod H.op).mem_nhds
      (show γ (0,x) ∈ _ from ⟨h₀,hd⟩))).comp hg
  have hs : (A.c j).symm ((F ∘ γ) (0,x)) ∈ (A.c i).source := by
    change (A.c j).symm (F (0,A.c j ((A.c i).symm x))) ∈ (A.c i).source
    rw [H.init _ hd,(A.c j).left_inv hj]
    exact (A.c i).map_target hx
  have hh : ContinuousAt ((A.c j).symm ∘ (F ∘ γ)) (0,x) :=
    ((A.c j).symm.continuousAt (H.val (show γ (0,x) ∈ _ from ⟨h₀,hd⟩))).comp (f := F ∘ γ) hf
  filter_upwards [he.eventually_nhds,hγ,hj',
    (show ContinuousAt (@Prod.snd ℝ E) (0,x) from continuousAt_snd).eventually ((A.c i).open_target.eventually_mem hx),
    hh.eventually ((A.c i).open_source.eventually_mem hs)] with q hq qg qj qi qs
  have hc : ContDiffAt ℝ ∞ γ q :=
    contDiffAt_fst.prodMk ((A.change i j _ qi qj).comp (f := Prod.snd) q contDiffAt_snd)
  have hF : ContDiffAt ℝ ∞ (F ∘ γ) q :=
    (H.sm.contDiffAt ((isOpen_Ioo.prod H.op).mem_nhds qg)).comp (f := γ) q hc
  exact ((A.change j i _ (H.val qg) qs).comp (f := F ∘ γ) q hF).congr_of_eventuallyEq hq

variable {B Z F : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

def flowJ (J : B × E → E →L[ℝ] E) (b : B) (f : ℝ × E → E) (p : ℝ × E) :=
  (Ring.inverse (slope f p)).comp ((J (b,f p)).comp (slope f p))

def flowForm (θ : B × E → E →L[ℝ] Z) (b : B) (f : ℝ × E → E) (p : ℝ × E) :=
  (θ (b,f p)).comp (slope f p)

theorem flow_smooth [CompleteSpace E]
    {J : B × E → E →L[ℝ] E} {θ : B × E → E →L[ℝ] Z}
    {f : ℝ × E → E} {p : ℝ × E} {b : B} (hf : ContDiffAt ℝ ∞ f p)
    (hs : IsUnit (slope f p)) (hj : ContDiffAt ℝ ∞ J (b,f p))
    (hθ : ContDiffAt ℝ ∞ θ (b,f p)) :
    ContDiffAt ℝ ∞ (flowJ J b f) p ∧ ContDiffAt ℝ ∞ (flowForm θ b f) p := by
  have hd : ContDiffAt ℝ ∞ (slope f) p :=
    (hf.fderiv_right (by simp)).clm_comp contDiffAt_const
  have hi : ContDiffAt ℝ ∞ Ring.inverse (slope f p) := by
    obtain ⟨u,he⟩ := hs
    rw [← he]
    exact contDiffAt_ringInverse ℝ u
  have ha : ContDiffAt ℝ ∞ (fun y => (b,f y)) p := contDiffAt_const.prodMk hf
  exact ⟨(hi.comp p hd).clm_comp ((hj.comp p ha).clm_comp hd),
    (hθ.comp p ha).clm_comp hd⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential
end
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

variable {X : fields A} {r : ℝ} {ψ : ℝ → Q → Q} {χ : ℝ → S → S}
    (hf : BundleFlow A X.val r ψ χ)

def pathJ (R : ν → Base m × (ℂ × Z) → (ℂ × Z) →L[ℝ] (ℂ × Z)) (b : Base m)
    (ψ : ℝ → Q → Q) (i : ι) (p : ℝ × ℂ) :=
  flowJ (R (C.idx i)) b (inChart A ψ (C.idx i)) (p.1,axis H e p.2)

def pathForm (θ : ν → Base m × (ℂ × Z) → (ℂ × Z) →L[ℝ] Z) (b : Base m)
    (ψ : ℝ → Q → Q) (i : ι) (p : ℝ × ℂ) :=
  flowForm (θ (C.idx i)) b (inChart A ψ (C.idx i)) (p.1,axis H e p.2)

def pathCoord (R : ν → Base m × (ℂ × Z) → (ℂ × Z) →L[ℝ] (ℂ × Z))
    (θ : ν → Base m × (ℂ × Z) → (ℂ × Z) →L[ℝ] Z) (b : Base m)
    (ψ : ℝ → Q → Q) (i : ι) (p : ℝ × ℂ) :=
  let k := pathJ C R b ψ i
  let ξ := pathForm C θ b ψ i
  (logJ (k (0,p.2)) (k p) (1,0),
   logForm (k (0,p.2)) (k p) (ξ (0,p.2)) (ξ p) (1,0))

omit [FiniteDimensional ℂ L] [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
include hf hz in
theorem path_initial :
    pathJ C R b ψ i (0,z) = chartJ C R i b z ∧
    pathForm C θ b ψ i (0,z) = chartForm C θ i b z := by
  let x := C.origin i z hz
  obtain ⟨hs,hi,hd⟩ := inChart_flow hf x.property
  have he := (tangent hs (fieldD X (C.idx i) x) hi hd).1
  change slope (inChart A ψ (C.idx i)) (0,axis H e z) = 1 at he
  have hx : inChart A ψ (C.idx i) (0,axis H e z) = axis H e z := hi.self_of_nhds
  simp [pathJ,pathForm,flowJ,flowForm,chartJ,chartForm,hx,he]
  exact ⟨rfl,rfl⟩

omit [FiniteDimensional ℂ L] [IsTopologicalGroup G] in
include h hb hz hf in
theorem path_smooth :
    ∀ᶠ p in 𝓝 ((0 : ℝ),z), ContDiffAt ℝ ∞ (pathJ C R b ψ i) p ∧
      ContDiffAt ℝ ∞ (pathForm C θ b ψ i) p := by
  let _ : CompleteSpace Z := FiniteDimensional.completeSpace ℂ Z
  let x := C.origin i z hz
  let f := inChart A ψ (C.idx i)
  let a := fun p : ℝ × ℂ => (p.1,axis H e p.2)
  have ha : ContDiff ℝ ∞ a := contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  obtain ⟨hs,hi,hd⟩ := inChart_flow hf x.property
  have he : slope f (a (0,z)) = 1 := (tangent hs (fieldD X (C.idx i) x) hi hd).1
  have hx : f (a (0,z)) ∈ (A.c (C.idx i)).target :=
    by
      have hh : f (a (0,z)) = x.val := hi.self_of_nhds
      rw [hh]
      exact x.property
  have hg : ContDiffAt ℝ ∞ (slope f) (a (0,z)) :=
    (hs.fderiv_right (by simp)).clm_comp contDiffAt_const
  have hu : IsUnit (slope f (a (0,z))) := he.symm ▸ isUnit_one
  have hy := (show ContinuousAt a (0,z) from ha.continuous.continuousAt).eventually
    ((smooth_flow_near hf x.property).and
     ((hg.continuousAt.eventually (Units.isOpen.eventually_mem hu)).and
       (hs.continuousAt.eventually ((A.c (C.idx i)).open_target.eventually_mem hx))))
  filter_upwards [hy] with p hp
  obtain ⟨_,h₁,h₂⟩ := h.smooth b hb _ _ hp.2.2
  obtain ⟨h₃,h₄⟩ := flow_smooth hp.1 hp.2.1 h₁ h₂
  exact ⟨h₃.comp (f := a) p ha.contDiffAt,h₄.comp (f := a) p ha.contDiffAt⟩

omit [FiniteDimensional ℂ L] [IsTopologicalGroup G] in
include h hb hz hf in
theorem path_coord_smooth :
    ∀ᶠ p in 𝓝 ((0 : ℝ),z), ContDiffAt ℝ ∞ (pathCoord C R θ b ψ i) p := by
  let _ : CompleteSpace Z := FiniteDimensional.completeSpace ℂ Z
  let k := pathJ C R b ψ i
  let a := fun p : ℝ × ℂ => ((0 : ℝ),p.2)
  have ha : ContDiff ℝ ∞ a := contDiff_const.prodMk contDiff_snd
  have hs := path_smooth C h hb i hz hf
  have hs' : ∀ᶠ p in 𝓝 ((0 : ℝ),z), ContDiffAt ℝ ∞ k (a p) ∧
      ContDiffAt ℝ ∞ (pathForm C θ b ψ i) (a p) :=
    (show ContinuousAt a (0,z) from ha.continuous.continuousAt).eventually hs
  have hj : ∀ u, k (0,z) (k (0,z) u) = -u := by
    dsimp only [k]
    rw [(path_initial (R := R) (θ := θ) (b := b) C i hz hf).1]
    exact fun u => (laws h hb (C.mem i z hz) u).1
  have hu : IsUnit (factor (k (a (0,z))) (k (0,z))) := by
    change IsUnit (factor (k (0,z)) (k (0,z)))
    rw [factor_center hj]
    exact isUnit_one
  have hd := smooth_factor (hs'.self_of_nhds.1.comp (f := a) (0,z) ha.contDiffAt)
    hs.self_of_nhds.1
  filter_upwards [hs,hs',hd.continuousAt.eventually (Units.isOpen.eventually_mem hu)] with p hp hq hv
  have hj' := hq.1.comp (f := a) p ha.contDiffAt
  have hφ := hq.2.comp (f := a) p ha.contDiffAt
  exact ((smooth_logJ hj' hp.1 hv).clm_apply (contDiffAt_const (c := ((1 : ℂ),(0 : Z))))).prodMk
    ((smooth_logForm hj' hp.1 hφ hp.2).clm_apply contDiffAt_const)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential.UnitSection
end

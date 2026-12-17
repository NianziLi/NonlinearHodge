import ComplexFiberBundle.Geometry.HodgeVariation.DiskTransitionDerivative

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
set_option maxHeartbeats 2400000

variable {ι B : Type} [Fintype ι]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
namespace TrimmedAtlas
variable (T : TrimmedAtlas ι)

/-- Source transitions, from i to j. -/
structure Trial (W : ι → ι → A × ℂ → ℂ) : Prop where
  change : ∀ i j z, z ∈ T.K i j →
    AnalyticAt ℂ (W i j) (0,z) ∧ W i j (0,z) = T.w i j z
  triple : ∀ i j k z, z ∈ T.K i j → z ∈ T.K i k →
    ∀ᶠ t in 𝓝 (0:A), W j k (t,W i j (t,z)) = W i k (t,z)

/-- Target transitions, from j to i. -/
structure Model (R : ι → ι → B × ℂ → ℂ) : Prop where
  change : ∀ i j z, z ∈ T.K i j →
    AnalyticAt ℂ (R i j) (0,T.w i j z) ∧ R i j (0,T.w i j z) = z ∧
    fderiv ℂ (R i j) (0,T.w i j z) (0,1) = T.g i j z
  triple : ∀ i j k z, z ∈ T.K i j → z ∈ T.K i k →
    ∀ᶠ p in 𝓝 ((0:B),T.w i k z), R i j (p.1,R j k p) = R i k p

variable {T} {W : ι → ι → A × ℂ → ℂ} {R : ι → ι → B × ℂ → ℂ}

/-- A correction to the identity in each disk. -/
def corrected (u : Unknown ι B) (i : ι) (z : ℂ) := z + eval z (u.1 i)

def Matches (T : TrimmedAtlas ι) (W : ι → ι → A × ℂ → ℂ) (R : ι → ι → B × ℂ → ℂ)
    (t : A) (u : Unknown ι B) : Prop :=
  ∀ i j z, z ∈ T.K i j → corrected u i z = R i j (u.2,corrected u j (W i j (t,z)))

def variation (R : ι → ι → B × ℂ → ℂ) (T : TrimmedAtlas ι) (b : B) (i j : ι) (z : ℂ) :=
  fderiv ℂ (R i j) (0,T.w i j z) (b,0)

end TrimmedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
set_option maxHeartbeats 2400000

variable {ι B : Type} [Fintype ι]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
namespace TrimmedAtlas
variable (T : TrimmedAtlas ι)

variable {T} {W : ι → ι → A × ℂ → ℂ} {R : ι → ι → B × ℂ → ℂ}

theorem Model.chain (hR : T.Model R) (b : B) (i j k : ι) (z : ℂ)
    (hj : z ∈ T.K i j) (hk : z ∈ T.K i k) :
    variation R T b i j z - variation R T b i k z +
      T.g i j z * variation R T b j k (T.w i j z) = 0 := by
  let q : B × ℂ := (0,T.w i k z)
  obtain ⟨hm,he,_⟩ := T.triple i j k z hj hk
  obtain ⟨h₁,_,h₁'⟩ := hR.change i j z hj
  obtain ⟨h₂,h₂',_⟩ := hR.change j k _ hm
  rw [he] at h₂ h₂'
  let f := fun p : B × ℂ => (p.1,R j k p)
  have hf : f q = (0,T.w i j z) := Prod.ext rfl h₂'
  let D := fderiv ℂ (R i j) (0,T.w i j z)
  have hd : HasFDerivAt (R i j) D (f q) := hf.symm ▸ h₁.differentiableAt.hasFDerivAt
  have hg := (ContinuousLinearMap.fst ℂ B ℂ).hasFDerivAt.prodMk h₂.differentiableAt.hasFDerivAt
  have ht := (hd.comp q (f := f) hg).congr_of_eventuallyEq
    (show R i k =ᶠ[𝓝 q] R i j ∘ f from (hR.triple i j k z hj hk).mono fun _ h => h.symm)
  have hs := congrArg (fun L : (B × ℂ) →L[ℂ] ℂ => L (b,0)) ht.fderiv
  change fderiv ℂ (R i k) q (b,0) = D (b, fderiv ℂ (R j k) q (b,0)) at hs
  have hx (v : ℂ) : D (b,v) = D (b,0) + T.g i j z * v := by
    rw [show (b,v) = (b,0) + v • ((0:B),(1:ℂ)) from by simp,map_add,map_smul]
    change _ + v * D (0,1) = _
    rw [show D (0,1) = _ from h₁',mul_comm v]
  unfold variation
  rw [hx] at hs
  rw [he,hs]
  ring

variable [FiniteDimensional ℂ B]

theorem Model.variationMap (hR : T.Model R) :
    ∃ C : B →L[ℂ] ↥T.cocycles, ∀ b i j z, z ∈ T.K i j →
      T.get i j z (C b).val = variation R T b i j z := by
  have ha (b : B) (i j : ι) (z : ℂ) (hz : z ∈ T.K i j) :
      AnalyticAt ℂ (variation R T b i j) z := by
    have hw : ContDiffAt ℂ ω (fun y => ((0:B),T.w i j y)) z :=
      contDiffAt_const.prodMk (T.hw i j z hz).contDiffAt
    have hr : ContDiffAt ℂ ω (R i j) (0,T.w i j z) := (hR.change i j z hz).1.contDiffAt
    have hd := hr.fderiv_right (m := ω) (by simp)
    exact ((hd.comp z hw).clm_apply contDiffAt_const).analyticAt
  let C (i j : ι) : B →L[ℂ] C(↥(T.K i j),ℂ) := by
    let L : B →ₗ[ℂ] C(↥(T.K i j),ℂ) := {
      toFun := fun b => ⟨fun z => variation R T b i j z,continuousOn_iff_continuous_domRestrict.mp
        (show ContinuousOn (variation R T b i j) (T.K i j) from
          fun z hz => (ha b i j z hz).continuousAt.continuousWithinAt)⟩
      map_add' := by
        intro b c
        apply ContinuousMap.ext
        intro z
        change fderiv ℂ (R i j) (0,T.w i j z) (b+c,0) =
          variation R T b i j z + variation R T c i j z
        rw [show (b+c,(0:ℂ)) = (b,0) + (c,0) by simp,map_add]
        rfl
      map_smul' := by
        intro a b
        apply ContinuousMap.ext
        intro z
        change fderiv ℂ (R i j) (0,T.w i j z) (a • b,0) = a • variation R T b i j z
        rw [show (a • b,(0:ℂ)) = a • (b,(0:ℂ)) by simp,map_smul]
        rfl }
    exact L.toContinuousLinearMap
  let H : B →L[ℂ] T.Cochains := ContinuousLinearMap.pi fun p => C p.1 p.2
  have he (b : B) (i j : ι) (z : ℂ) (hz : z ∈ T.K i j) :
      T.get i j z (H b) = variation R T b i j z := T.get_mem i j hz _
  have hm (b : B) : H b ∈ T.cocycles := by
    refine ⟨fun i j => ?_,fun i j k z hj hk => ?_⟩
    · have h : DifferentiableOn ℂ (variation R T b i j) (interior (T.K i j)) := fun z hz =>
        (ha b i j z (interior_subset hz)).differentiableAt.differentiableWithinAt
      exact h.congr (fun z hz => he b i j z (interior_subset hz))
    · change T.get i j z (H b) - T.get i k z (H b) +
        T.g i j z * T.get j k (T.w i j z) (H b) = 0
      rw [he _ _ _ _ hj,he _ _ _ _ hk,he _ _ _ _ (T.triple i j k z hj hk).1]
      exact hR.chain b i j k z hj hk
  exact ⟨H.codRestrict T.cocycles hm,he⟩

end TrimmedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end

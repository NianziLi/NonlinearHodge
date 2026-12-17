import ComplexFiberBundle.Geometry.HodgeVariation.AdjointPatchLift

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.Algebra.SemisimpleAdjointCovering
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

open ComplexSemisimple
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P E S G ι κ κ₀ η Z : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {A : Atlas P E S G ι} {j : CurveAtlas S κ} {D : Charts S (Fin 2 → ℝ) κ₀}
  {H : Charts G Z η} {e : η} {u : FixedTensor ι E Z}
  [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

variable (V : FramedAtlas A j H u) (pr : Principal A D H)
    (hg : ComplexSemisimple H e)
    {a : ℕ → κ → ℂ → G} {B : κ → ℂ → Op Z}

structure RealizesAdjoint (e : η) (B : κ → ℂ → Op Z) (β : κ → ℂ → G) : Prop where
  hol : ∀ i z, z ∈ (j.e i).target → GroupAt H (β i) z
  glue : ∀ i m x, x ∈ (j.e i).source → x ∈ (j.e m).source →
    β i (j.e i x) = V.gaugeTransition pr i m x * β m (j.e m x) * (V.gaugeTransition pr i m x)⁻¹
  adjoint : ∀ i z, z ∈ (j.e i).target → adjointAt H e (β i z) = B i z

variable {V pr}

theorem on_compact_near {X : Type*} [TopologicalSpace X] {F : ℕ → X → Prop} {W : Set X}
    (hw : IsCompact W) (h : ∀ z ∈ W, ∀ᶠ p : ℕ × X in atTop ×ˢ 𝓝 z, F p.1 p.2) :
    ∀ᶠ n in atTop, ∀ z ∈ W, ∀ᶠ y in 𝓝 z, F n y := by
  have he : ∀ᶠ p : ℕ × X in atTop ×ˢ 𝓝ˢ W, F p.1 p.2 := hw.mem_prod_nhdsSet_of_forall h
  obtain ⟨s,hs,t,ht,hst⟩ := eventually_prod_iff.mp he
  filter_upwards [hs] with n hn z hz
  exact (show ∀ᶠ y in 𝓝 z, t y from nhds_le_nhdsSet hz ht).mono fun _ hy => hst hn hy

namespace AdjointLiftData

variable (L : V.AdjointLiftData pr e a B) {β : ℕ → κ → ℂ → G}
    (K : LiftChart H e) {k : ℕ} {W : Fin k → Set ℂ} (I : Fin k → κ)

include hg L

theorem lift_of_agreement [∀ r, CompactSpace (W r)]
    (hw : ∀ r, W r ⊆ (j.e (I r)).target)
    (hc : ∀ x, ∃ r, x ∈ (j.e (I r)).source ∧ j.e (I r) x ∈ interior (W r))
    (hβ : ∀ n i m x, x ∈ (j.e i).source → x ∈ (j.e m).source →
      β n i (j.e i x) = V.gaugeTransition pr i m x * β n m (j.e m x) *
        (V.gaugeTransition pr i m x)⁻¹)
    (he : ∀ i z, z ∈ (j.e i).target → ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z,
      β p.1 i p.2 = K.corrected (a p.1 i p.2) (B i p.2)) :
    ∀ᶠ n in atTop, V.RealizesAdjoint pr e B (β n) := by
  have hh (r : Fin k) : ∀ᶠ n in atTop, ∀ z ∈ W r, ∀ᶠ y in 𝓝 z,
      adjointAt H e (β n (I r) y) = B (I r) y ∧ ContinuousAt (β n (I r)) y := by
    let i := I r
    have hd : ∀ᶠ n in atTop, ∀ z ∈ W r, ∀ᶠ y in 𝓝 z,
        β n i y = K.corrected (a n i y) (B i y) ∧
        adjointAt H e (K.corrected (a n i y) (B i y)) = B i y ∧
        ContinuousAt (fun t => K.corrected (a n i t) (B i t)) y := by
      apply on_compact_near (isCompact_iff_compactSpace.mpr inferInstance)
      intro z hz
      exact (he i z (hw r hz)).and ((L.localData i).correct_near hg K (hw r hz))
    filter_upwards [hd] with n hn z hz
    filter_upwards [(hn z hz).eventually_nhds] with y hy
    obtain ⟨h₁,h₂,h₃⟩ := hy.self_of_nhds
    exact ⟨(congrArg (adjointAt H e) h₁).trans h₂,
      h₃.congr_of_eventuallyEq (hy.mono fun _ h => h.1)⟩
  filter_upwards [eventually_all.mpr hh] with n hn
  have hd (i : κ) (z : ℂ) (hz : z ∈ (j.e i).target) :
      adjointAt H e (β n i z) = B i z ∧ ContinuousAt (β n i) z := by
    let x := (j.e i).symm z
    have hi : x ∈ (j.e i).source := (j.e i).map_target hz
    obtain ⟨r,hr,hm⟩ := hc x
    let m := I r
    have h₁ := (hn r _ (interior_subset hm)).self_of_nhds
    have he₁ := (L.localData i).overlap_limit hg (L.localData m) ((j.e i).map_source hi)
      ((j.e m).map_source hr) (L.overlap i m x hi hr)
    have he₂ := hβ n i m x hi hr
    have he₃ : j.e i x = z := (j.e i).right_inv hz
    rw [he₃] at he₁ he₂
    refine ⟨?_,?_⟩
    · rw [he₂,hg.ad_mul,hg.ad_mul,h₁.1,he₁]
    · have ht := (V.gaugeTransition_continuous pr i m hi hr).comp
        ((j.e i).continuousAt_symm hz)
      have hv := h₁.2.comp (f := j.e m ∘ (j.e i).symm)
        (((j.e m).continuousAt hr).comp ((j.e i).continuousAt_symm hz))
      apply ((ht.mul hv).mul ht.inv).congr_of_eventuallyEq
      filter_upwards [(j.e i).open_target.mem_nhds hz,
        ((j.e i).continuousAt_symm hz) ((j.e m).open_source.mem_nhds hr)] with y hy hy'
      have hy₁ := hβ n i m _ ((j.e i).map_target hy) hy'
      rw [(j.e i).right_inv hy] at hy₁
      exact hy₁
  refine ⟨?_,hβ n,fun i z hz => (hd i z hz).1⟩
  intro i z hz
  apply GaugeLimit.groupAt_of_adjoint hg (hd i z hz).2
  apply ((L.localData i).hol z hz).congr_of_eventuallyEq
  filter_upwards [(j.e i).open_target.mem_nhds hz] with y hy
  exact (hd i y hy).1


open ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso

theorem gauge_lift [T2Space S] [∀ r, CompactSpace (W r)]
    (hw : ∀ r, W r ⊆ (j.e (I r)).target)
    (hc : ∀ x, ∃ r, x ∈ (j.e (I r)).source ∧ j.e (I r) x ∈ interior (W r)) :
    ∃ β : ℕ → κ → ℂ → G, (∀ᶠ n in atTop, V.RealizesAdjoint pr e B (β n)) ∧
      (∀ i z, z ∈ (j.e i).target → Tendsto
        (fun p : ℕ × ℂ => a p.1 i p.2 * (β p.1 i p.2)⁻¹) (atTop ×ˢ 𝓝 z) (𝓝 1)) ∧
      (∀ i z, z ∈ (j.e i).target → ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z,
        a p.1 i p.2 * (β p.1 i p.2)⁻¹ ∈ (H.c e).source ∧
        DifferentiableAt ℂ (fun y => H.c e (a p.1 i y * (β p.1 i y)⁻¹) - H.c e 1) p.2) ∧
      ∀ i l, TendstoLocallyUniformlyOn (fun n => iteratedDeriv l
        (fun y => H.c e (a n i y * (β n i y)⁻¹) - H.c e 1)) (fun _ => 0)
        atTop (j.e i).target := by
  let _ : CompleteSpace Z := FiniteDimensional.completeSpace ℂ _
  obtain ⟨K⟩ := hg.adjoint_lift_chart
  have hc' := hc
  choose σ hσ using hc'
  let β := patchLift V pr K a B I σ
  have he : ∀ i z, z ∈ (j.e i).target → ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z,
      β p.1 i p.2 = K.corrected (a p.1 i p.2) (B i p.2) :=
    fun i z hz => L.patchLift_agrees hg K I σ hw
      (fun x => ⟨(hσ x).1,interior_subset (hσ x).2⟩) i hz
  have hβ := L.lift_of_agreement hg K I hw hc
    (fun n i m _ => patchLift_glue K I σ V pr a B (fun x => (hσ x).1) n i m) he
  have hu : ∀ i z, z ∈ (j.e i).target → ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z,
      a p.1 i p.2 * (β p.1 i p.2)⁻¹ = K.correction (a p.1 i p.2) (B i p.2) := by
    intro i z hz
    filter_upwards [he i z hz] with p hp
    rw [hp,K.cancel_corrected]
  have ht : ∀ i z, z ∈ (j.e i).target → Tendsto
      (fun p : ℕ × ℂ => a p.1 i p.2 * (β p.1 i p.2)⁻¹) (atTop ×ˢ 𝓝 z) (𝓝 1) := by
    intro i z hz
    exact ((L.localData i).correction_limit hg K hz).congr'
      ((hu i z hz).mono fun _ hy => hy.symm)
  have hd : ∀ i z, z ∈ (j.e i).target → ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z,
      a p.1 i p.2 * (β p.1 i p.2)⁻¹ ∈ (H.c e).source ∧
      DifferentiableAt ℂ (fun y => H.c e (a p.1 i y * (β p.1 i y)⁻¹) - H.c e 1) p.2 := by
    intro i z hz
    obtain ⟨s,hs,t,ht',hst⟩ := eventually_prod_iff.mp (hu i z hz)
    filter_upwards [(L.localData i).correction_hol hg K hz,tendsto_fst.eventually hs,
      tendsto_snd.eventually ht'.eventually_nhds] with p hp hn hy
    refine ⟨?_,hp.2.congr_of_eventuallyEq ?_⟩
    · rw [hst hn hy.self_of_nhds]
      exact hp.1
    · filter_upwards [hy] with y h
      rw [hst hn h]
  refine ⟨β,hβ,ht,hd,?_⟩
  intro i l
  let F := fun n y => H.c e (a n i y * (β n i y)⁻¹) - H.c e 1
  have hh : TendstoLocallyUniformlyOn F (fun _ => 0) atTop (j.e i).target := by
    apply joint_locally_uniform (j.e i).open_target
    intro z hz
    have hl := (((H.c e).continuousAt hg.identityChart).tendsto.comp (ht i z hz)).sub
      (tendsto_const_nhds (x := H.c e 1))
    rw [sub_self] at hl
    exact hl
  have h₀ : iteratedDeriv l (fun _ : ℂ => (0:Z)) = fun _ => 0 := by
    induction l with
    | zero => rw [iteratedDeriv_zero]
    | succ l ih => rw [iteratedDeriv_succ,ih]; ext; simp
  rw [← h₀]
  exact holomorphic_jet_limit (j.e i).open_target hh
    (fun _ hz => (hd i _ hz).mono fun _ hy => hy.2) l

end AdjointLiftData
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end

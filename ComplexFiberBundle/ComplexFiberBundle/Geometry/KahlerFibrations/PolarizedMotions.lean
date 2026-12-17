import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedComplexFlow

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  {ι : Type*} {L : LineAtlas n Y ι}

local notation "E" => Coord n

open private dChart dBack from ComplexFiberBundle.Geometry.KahlerFibrations.CompactHolomorphicFlow

variable [CompactSpace Y] [T2Space Y] {d : ℕ}

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] in
private theorem joint {F : (Fin d → ℂ) × Y → Y} (h : Regular E F) :
    ∀ᶠ t in 𝓝 (0 : Fin d → ℂ), ∀ y, MDifferentiableAt
      ((𝓘(ℂ,Fin d → ℂ)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) F (t,y) := by
  have hh : ∀ᶠ t in 𝓝 (0 : Fin d → ℂ), ∀ y ∈ (univ : Set Y), MDifferentiableAt
      ((𝓘(ℂ,Fin d → ℂ)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) F (t,y) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    let a := chartAt E x
    let k := fun p : (Fin d → ℂ) × Y => (p.1,a p.2)
    have ha : x ∈ a.source := mem_chart_source _ _
    have hk : ContinuousAt k (0,x) :=
      continuousAt_fst.prodMk ((a.continuousAt ha).comp continuousAt_snd)
    have ev : ∀ᶠ p in 𝓝 ((0 : Fin d → ℂ),x),
        p.2 ∈ a.source ∧ F p ∈ a.source ∧ DifferentiableAt ℂ (coordinates F x) (k p) := by
      filter_upwards [continuousAt_snd.tendsto (a.open_source.mem_nhds ha),
        hk.tendsto.eventually (h.2 x)] with p hp hq
      refine ⟨hp,?_,hq.2⟩
      have q : F (p.1,a.symm (a p.2)) ∈ a.source := hq.1
      rwa [a.left_inv hp] at q
    filter_upwards [eventually_eventually_nhds.mpr ev] with p hp
    have ht := hp.self_of_nhds
    have hk' : MDifferentiableAt ((𝓘(ℂ,Fin d → ℂ)).prod 𝓘(ℂ,E))
        𝓘(ℂ,(Fin d → ℂ) × E) k p :=
      mdifferentiableAt_fst.prodMk_space ((dChart ht.1).comp p mdifferentiableAt_snd)
    have hw := (mdifferentiableAt_iff_differentiableAt.mpr ht.2.2).comp p hk'
    have he (q : (Fin d → ℂ) × Y) (hq : q.2 ∈ a.source) :
        coordinates F x (k q) = a (F q) := by
      change a (F (q.1,a.symm (a q.2))) = _
      rw [a.left_inv hq]
    have ho : (coordinates F x ∘ k) p ∈ a.target := by
      rw [Function.comp_apply,he p ht.1]
      exact a.map_source ht.2.1
    apply ((dBack ho).comp p hw).congr_of_eventuallyEq
    filter_upwards [hp] with q hq
    simp only [Function.comp_apply,he q hq.1]
    exact (a.left_inv hq.2.1).symm
  exact hh.mono fun _ ht y => ht y (mem_univ _)

/-- Compose in list order, and compose inverse motions in reverse order.
The differential at the identity adds their infinitesimal fields. -/
private theorem compose_lifted (L : LineAtlas n Y ι) (W : Fin d → holFields E Y)
    (hW : ∀ i, ∃ b, LinearLift L (W i) b) (l : List (Fin d)) :
    ∃ F : (Fin d → ℂ) → polarizedGroup L, F 0 = 1 ∧
      Regular E (fun p : (Fin d → ℂ) × Y => (F p.1).val.e p.2) ∧
      Regular E (fun p : (Fin d → ℂ) × Y => (F p.1).val.e.symm p.2) ∧
      ∀ y u v, fderiv ℂ (coordinates (fun p : (Fin d → ℂ) × Y => (F p.1).val.e p.2) y)
        (0,origin E y) (u,v) = (l.map fun i => u i • (W i).val y).sum + v := by
  induction l with
  | nil =>
    refine ⟨fun _ => 1,rfl,regular_id,regular_id,?_⟩
    intro y u v
    change fderiv ℂ (coordinates (Prod.snd : (Fin d → ℂ) × Y → Y) y)
      (0,origin E y) (u,v) = _
    rw [(coordinates_id y).fderiv_eq,fderiv_snd,List.map_nil,List.sum_nil,zero_add]
    rfl
  | cons i l ih =>
    obtain ⟨F,h0,hf,hb,hd⟩ := ih
    obtain ⟨_,h⟩ := hW i
    obtain ⟨G,hg0,hg,hg',hgd⟩ := polarizedComplexFlow h
    let k : (Fin d → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have p := compose k hf hg
    have q := compose k regular_id hg'
    refine ⟨fun u => G (u i) * F u,?_,p.1,
      (compose (ContinuousLinearMap.id ℂ _) q.1 hb).1,?_⟩
    · change G 0 * F 0 = _
      rw [hg0,h0,one_mul]
    · intro y u v
      exact (p.2 y u v).trans (by
        rw [hgd,hd,List.map_cons,List.sum_cons,add_assoc]
        rfl)

/-- Multiparameter holomorphic polarized motions with prescribed
infinitesimal fields and jointly holomorphic inverse evaluation. -/
theorem polarizedMotions (L : LineAtlas n Y ι) (W : Fin d → holFields E Y)
    (hW : ∀ i, ∃ b, LinearLift L (W i) b) :
    ∃ F : (Fin d → ℂ) → polarizedGroup L, F 0 = 1 ∧
      (∀ᶠ p in 𝓝 (0 : Fin d → ℂ), ∀ y,
        MDifferentiableAt ((𝓘(ℂ,Fin d → ℂ)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E)
          (fun q : (Fin d → ℂ) × Y => (F q.1).val.e q.2) (p,y) ∧
        MDifferentiableAt ((𝓘(ℂ,Fin d → ℂ)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E)
          (fun q : (Fin d → ℂ) × Y => (F q.1).val.e.symm q.2) (p,y)) ∧
      ∀ y v, fderiv ℂ (fun p => chartAt E y ((F p).val.e y)) 0 v =
        ∑ i, v i • (W i).val y := by
  obtain ⟨F,h0,hf,hb,hd⟩ := compose_lifted L W hW Finset.univ.toList
  refine ⟨F,h0,?_,fun y v => ?_⟩
  · filter_upwards [joint hf,joint hb] with p hp hp' y
    exact ⟨hp y,hp' y⟩
  · let k := fun p : Fin d → ℂ => (p,origin E y)
    have dk : HasFDerivAt k (ContinuousLinearMap.inl ℂ (Fin d → ℂ) E) 0 :=
      (hasFDerivAt_id (𝕜 := ℂ) (0 : Fin d → ℂ)).prodMk (hasFDerivAt_const _ _)
    have e := ((hf.2 y).self_of_nhds.2.hasFDerivAt.comp (f := k) 0 dk)
    have de := DFunLike.congr_fun e.fderiv v
    simp only [Function.comp_def,coordinates,k,back_origin,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply] at de
    rw [de,hd,add_zero,← List.sum_toFinset _ Finset.univ.nodup_toList,Finset.toList_toFinset]

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

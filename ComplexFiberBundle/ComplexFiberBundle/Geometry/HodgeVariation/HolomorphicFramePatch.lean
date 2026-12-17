import ComplexFiberBundle.Geometry.HodgeVariation.SmoothPrincipalCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.RawPrincipalDerivative
import ComplexFiberBundle.Geometry.HodgeVariation.RelativeHolomorphicCoefficient
import ComplexFiberBundle.Geometry.HodgeVariation.FrameReading

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart.FrameSelection

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S G E Z κ η ι : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : Parameter} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {V : T.Pts → Type*} [∀ t, TopologicalSpace (V t)] {t₀ : T.Pts}
    {A : ∀ t, Atlas (V t) E S G ι} {α : Type*}
    {c : T.Pts → α → OpenPartialHomeomorph S ℂ}
    {fr : Marked.Frames T V α Z} {u : T.Pts → FixedTensor ι E Z}

variable (X : FrameSelection T A D H c fr t₀)

/-- The given family coefficient in a selected frame, written in the
ambient order of the parameter and curve coordinates. -/
def coeff (i : S) (q : Coord T.dim × ℂ) : Z :=
  fr.coeff (X.J i) (X.z i) (q.2,ret t₀ q.1)

theorem coeff_hol (hf : Marked.familyIn (D := T) (X := fun _ => S) A c H u fr)
    (i : S) {t : T.Pts} {z : ℂ} (hd : (z,t) ∈ fr.domain (X.J i) (X.z i)) :
    DifferentiableAt ℂ (X.coeff i) (t.val,z) := by
  obtain ⟨f,hf',he⟩ := (hf.2.1 _ _ _ hd).2
  let g := fun q : Coord T.dim × ℂ => (q.2,ret t₀ q.1)
  have hc : ContinuousAt g (t.val,z) :=
    continuousAt_snd.prodMk_nhds
      ((ret_cont X.Y.parameter t₀ t.property).comp (f := Prod.fst) (x := (t.val,z)) continuousAt_fst)
  have hg : Tendsto g (𝓝 (t.val,z)) (𝓝 (z,t)) := by
    have h := hc.tendsto
    simpa only [g,ret_val] using h
  have h₁ : DifferentiableAt ℂ f (z,t.val) := hf'.self_of_nhds
  have h₂ : DifferentiableAt ℂ (fun q : Coord T.dim × ℂ => f (q.2,q.1)) (t.val,z) :=
    h₁.comp (f := fun q : Coord T.dim × ℂ => (q.2,q.1)) (t.val,z)
      (differentiableAt_snd.prodMk differentiableAt_fst)
  apply h₂.congr_of_eventuallyEq
  filter_upwards [hg.eventually he,continuousAt_fst.eventually
    (X.Y.parameter.eventually_mem t.property)] with y hy hy'
  change fr.coeff (X.J i) (X.z i) (y.2,ret t₀ y.1) = f (y.2,(ret t₀ y.1).val) at hy
  rw [val_ret t₀ hy'] at hy
  exact hy

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

/-- The real product coordinates with the holomorphic relative form of
the classifying family, transported by the inverse group coordinate. -/
def patch (hg : ComplexSemisimple H e)
    (hf : Marked.familyIn (D := T) (X := fun _ => S) A c H u fr)
    (r i : S) (l : ι) (k : η) : Raw.Patch (Coord T.dim) (ℂ × Z) E Z where
  c := X.chart hg r i l k
  first := ((X.smoothAtlas hg).2.2.2 r i l k).2.1
  smooth := ((X.smoothAtlas hg).2.2.2 r i l k).2.2.1
  inverseSmooth := ((X.smoothAtlas hg).2.2.2 r i l k).2.2.2
  a := relativeForm H e k (X.coeff i)
  hol := by
    intro q hq
    have hm := (X.chart hg r i l k).map_target hq
    obtain ⟨_,hb,hk,t,_,ht,_,_,hd,_⟩ := X.coordinate hg r i l k _ hm
    rw [(X.chart hg r i l k).right_inv hq] at hb hk hd
    apply DifferentiableAt.differentiableWithinAt
    apply relativeForm_hol hg hk
    rw [hb,← ht]
    exact X.coeff_hol hf i hd

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart.FrameSelection
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart.FrameSelection

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S G E Z κ η ι : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : Parameter} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {V : T.Pts → Type*} [∀ t, TopologicalSpace (V t)] {t₀ : T.Pts}
    {A : ∀ t, Atlas (V t) E S G ι} {α : Type*}
    {c : T.Pts → α → OpenPartialHomeomorph S ℂ}
    {fr : Marked.Frames T V α Z} {u : T.Pts → FixedTensor ι E Z}

variable (X : FrameSelection T A D H c fr t₀)

/-- Only the derivative in the curve coordinate contributes. A map with
locally constant first coordinate has zero derivative in this coordinate. -/
private theorem fst_zero {f : Z → ℂ × Z} {z : Z} {a : ℂ}
    (h : ∀ᶠ y in 𝓝 z, (f y).1 = a) (w : Z) :
    (fderiv ℝ f z w).1 = 0 := by
  by_cases hd : DifferentiableAt ℝ f z
  · have hc : HasFDerivAt (fun y => (f y).1) (0 : Z →L[ℝ] ℂ) z :=
      (hasFDerivAt_const a z).congr_of_eventuallyEq h
    exact DFunLike.congr_fun (hd.hasFDerivAt.fst.unique hc) w
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

/-- In an actual family frame the curve coordinate of a principal
orbit is constant, so the relative form annihilates the orbit tangent. -/
theorem frame_horizontal (hg : ComplexSemisimple H e)
    (hf : Marked.familyIn (D := T) (X := fun _ => S) A c H u fr)
    (r i : S) (l : ι) (k : η) (b : Coord T.dim) (p : V t₀)
    (hl : p ∈ ((A t₀).c l).source)
    (hc : (b,(A t₀).c l p) ∈ (X.patch hg hf r i l k).c.source) (w : Z) :
    let C := X.patch hg hf r i l k
    C.a (C.c (b,(A t₀).c l p))
      (fderiv ℝ (Raw.orbit (A t₀) H e l C b p) (H.c e 1) w) = 0 := by
  intro C
  let f := Raw.orbit (A t₀) H e l C b p
  let v := fun z => (A t₀).R ((H.c e).symm z) p
  have hv : v (H.c e 1) = p := by
    simp only [v,(H.c e).left_inv hg.identityChart,(X.Y.pr t₀).unit]
  have cv : ContinuousAt v (H.c e 1) :=
    (X.Y.pr t₀).joint.continuousAt.comp (f := fun z => ((H.c e).symm z,p))
      (((H.c e).symm.continuousAt ((H.c e).map_source hg.identityChart)).prodMk_nhds
        continuousAt_const)
  have hm : v (H.c e 1) ∈ ((A t₀).c l).source := by rwa [hv]
  have cm : ContinuousAt (fun z => (b,(A t₀).c l (v z))) (H.c e 1) :=
    continuousAt_const.prodMk_nhds ((((A t₀).c l).continuousAt hm).comp (f := v) cv)
  have hq : (b,(A t₀).c l (v (H.c e 1))) ∈ C.c.source := by rw [hv]; exact hc
  have hz : ∀ᶠ z in 𝓝 (H.c e 1), (f z).1 = c (ret t₀ b) (X.J i) ((A t₀).π p) := by
    filter_upwards [cv.eventually (((A t₀).c l).open_source.eventually_mem hm),
      cm.eventually (C.c.open_source.eventually_mem hq)] with z h₁ h₂
    have h₃ := (X.reads hg (r := r) (i := i) (l := l) (k := k)
      (p := (b,(A t₀).c l (v z))) h₂).coord
    change (f z).1 = c (ret t₀ b) (X.J i)
      ((A t₀).π (((A t₀).c l).symm ((A t₀).c l (v z)))) at h₃
    have he : (A t₀).π p = (A t₀).π (v z) := ((A t₀).fibers p _).2 ⟨_,rfl⟩
    rwa [((A t₀).c l).left_inv h₁,← he] at h₃
  change relativeForm H e k (X.coeff i) (C.c (b,(A t₀).c l p)) (fderiv ℝ f (H.c e 1) w) = 0
  rw [relativeForm_apply,fst_zero hz,zero_smul]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart.FrameSelection
end

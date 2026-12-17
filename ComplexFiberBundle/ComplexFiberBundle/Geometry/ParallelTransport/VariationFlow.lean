import ComplexFiberBundle.Geometry.ParallelTransport.VerticalDirection


/-!
# Spatial derivative of the real horizontal equation

The mixed derivative calculation uses the smooth representative on a
neighborhood in the real product. It gives the variation equation at
each point including the endpoints. The coefficient operator depends
continuously on time by the smooth extension of the velocity. The
preservation property is locally constant along each trajectory,
so connectedness propagates it along the entire time interval.
-/

open TopologicalSpace Set Filter
open scoped Topology ContDiff Manifold NNReal
open NzLean.HolomorphicConnections.RealBundleTransport
open NzLean.HolomorphicConnections.Definition310 (timeInterval velocity)
namespace ComplexFiberBundle.Geometry.ParallelTransport.Intrinsic
noncomputable section
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000
universe u

open private velocityOfExtension smoothField from ComplexFiberBundle.Geometry.ParallelTransport.SmoothHorizontalTransport
open private directionalVariation from ComplexFiberBundle.Geometry.ParallelTransport.WirtingerEvolution

variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S}
variable {P : ComplexBundle n m Y f}

def speed (n : ℕ) [ChartedSpace (Coord n) S] (γ : ℝ → S) (s : S) (t : ℝ) :=
  velocity (fun r => chartAt (Coord n) s (γ r)) t

def Bt (A : OneZeroConnection P) (γ : ℝ → S) (C : Coord m → ℝ → X)
    (u : Coord m) (i : S × Y) (t : ℝ) :=
  fiberLin A i (speed n γ i.1 t) (P.chart i (C u t))

def Rt (A : OneZeroConnection P) (γ : ℝ → S) (C : Coord m → ℝ → X)
    (u : Coord m) (i : S × Y) (t : ℝ) :=
  rate A i (speed n γ i.1 t) (P.chart i (C u t))

variable {A : OneZeroConnection P} {γ : ℝ → S} {C : Coord m → ℝ → X} {u : Coord m}

theorem Variation.lift (h : Variation A γ C u) (i : S × Y)
    {t : ℝ} (ht : t ∈ timeInterval) (hi : C u t ∈ (P.chart i).source) :
    HasDerivWithinAt (fun r => P.chart i (C u r))
      (H A i (speed n γ i.1 t) (P.chart i (C u t))) timeInterval t :=
  (((horizontal_iff_coordinateODE P A γ timeInterval (C u)).mp
    h.horizontal.self_of_nhds).2 t ht).2 i hi

theorem Variation.variationAt (h : Variation A γ C u) (i : S × Y)
    {t : ℝ} (ht : t ∈ timeInterval) (hi : C u t ∈ (P.chart i).source) :
    HasDerivWithinAt (Jc P C u i) (Rt A γ C u i t) timeInterval t ∧
      ∀ v, HasDerivWithinAt (fun r => L P C u i r v)
        (Bt A γ C u i t (L P C u i t v)) timeInterval t := by
  have hz := (P.chart i).map_source hi
  constructor
  · have dj := ((P.smooth_J i _ hz).differentiableAt (by simp)).hasFDerivAt
    exact dj.comp_hasDerivWithinAt t (h.lift i ht hi)
  let b := speed n γ i.1 t
  let x := P.chart i (C u t)
  let F : Coord m → Coord m := fun y => (H A i b (x.1,y)).2
  obtain ⟨G,hG,he⟩ := h.extensionAt i t ht hi
  have hs : Wirtinger.SmoothExtension (Z P C i) timeInterval t u :=
    ⟨G,hG,he.mono fun _ hq htq => (hq htq).2⟩
  have hf : DifferentiableAt ℝ F (Z P C i t u) := by
    have d := (H_smooth A i b x hz).differentiableAt (by simp)
    exact (d.comp (f := fun y : Coord m => (x.1,y)) x.2 ((differentiableAt_const x.1).prodMk differentiableAt_id)).snd
  have ho : ∀ᶠ y in 𝓝 u, HasDerivWithinAt (fun r => Z P C i r y)
      (F (Z P C i t y)) timeInterval t := by
    filter_upwards [h.horizontal,(h.slice i ht hi).2] with y hy hc
    have et := ((horizontal_iff_coordinateODE P A γ timeInterval (C y)).mp hy).2 t ht
    have h₁ : (P.chart i (C y t)).1 = x.1 := by
      unfold x
      rw [P.chart_eq i _ hc,P.chart_eq i _ hi,et.1,(h.horizontal.self_of_nhds.2 t ht).1]
    have e : F (Z P C i t y) = (H A i b (P.chart i (C y t))).2 := by
      unfold F
      rw [← h₁]
      rfl
    rw [e]
    exact (et.2 i hc).snd
  exact directionalVariation ht (uniqueDiffOn_Icc zero_lt_one t ht) hs hf ho

theorem Variation.continuousBt (h : Variation A γ C u) (hg : SmoothBundlePath n γ)
    (i : S × Y) {t : ℝ} (ht : t ∈ timeInterval) (hi : C u t ∈ (P.chart i).source) :
    ContinuousWithinAt (Bt A γ C u i) timeInterval t := by
  have eq := h.horizontal.self_of_nhds
  have hs : γ t ∈ (chartAt (Coord n) i.1).source := by
    rw [← (eq.2 t ht).1]
    exact P.inBase i _ hi
  obtain ⟨D,σ,hD,htD,hσ,hagree⟩ := hg.2 i.1 t ht hs
  obtain ⟨G,hG,he⟩ := h.extensionAt i t ht hi
  let g := fun r => G (r,u)
  let F := fun r y => (H A i (deriv σ r) (σ r,y)).2
  have e : (σ t, g t) = P.chart i (C u t) := by
    apply Prod.ext
    · rw [P.chart_eq i _ hi,(eq.2 t ht).1]
      exact (hagree ⟨htD,ht⟩).symm
    · exact (he.self_of_nhds ht).2.symm
  have dσ := hσ.contDiffAt (hD.mem_nhds htD)
  have hd : ContDiffAt ℝ ∞ g t :=
    hG.comp (f := fun r : ℝ => (r,u)) t (contDiffAt_id.prodMk contDiffAt_const)
  have dF : ContDiffAt ℝ ∞ (Function.uncurry F) (t,g t) := by
    have hu := (smoothField P A i D hD σ hσ).contDiffAt
      ((hD.prod (P.chart i).open_target).mem_nhds
        (show (t,σ t,g t) ∈ D ×ˢ (P.chart i).target from
          ⟨htD, e.symm ▸ (P.chart i).map_source hi⟩))
    let f₀ : ℝ × Coord m → ℝ × TotalModel n m := fun q => (q.1,σ q.1,q.2)
    have h₀ : ContDiffAt ℝ ∞ f₀ (t,g t) :=
      contDiffAt_fst.prodMk
        ((dσ.comp (f := Prod.fst) (t,g t) contDiffAt_fst).prodMk contDiffAt_snd)
    exact (hu.comp (t,g t) h₀).snd
  have hh := dF.fderiv hd (by simp)
  apply hh.continuousAt.continuousWithinAt.congr_of_eventuallyEq
  · have near : ∀ᶠ r in 𝓝 t, (r,u).1 ∈ timeInterval →
        C u r ∈ (P.chart i).source ∧ Z P C i r u = g r :=
      (continuousAt_id.prodMk (continuousAt_const (y := u))).tendsto.eventually he
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hD.mem_nhds htD), near.filter_mono nhdsWithin_le_nhds]
      with r hr hrD hq
    have heq : P.chart i (C u r) = (σ r, g r) := by
      apply Prod.ext
      · rw [P.chart_eq i _ (hq hr).1,(eq.2 r hr).1]
        exact hagree ⟨hrD,hr⟩
      · exact (hq hr).2
    unfold Bt speed
    rw [heq,velocityOfExtension hr hD hrD hσ hagree]
    rfl
  · unfold Bt speed
    rw [← e,velocityOfExtension ht hD htD hσ hagree]
    rfl

def LinearAtTime (P : ComplexBundle n m Y f) (C : Coord m → ℝ → X) (u : Coord m)
    (J₀ : Coord m →L[ℝ] Coord m) (t : ℝ) :=
  ∀ i, C u t ∈ (P.chart i).source → Preserved J₀ (Jc P C u i t) (L P C u i t)

theorem Variation.inOne (h : Variation A γ C u) (i : S × Y)
    {t : ℝ} (ht : t ∈ timeInterval) (hi : C u t ∈ (P.chart i).source)
    (J₀ : Coord m →L[ℝ] Coord m) :
    LinearAtTime P C u J₀ t ↔ Preserved J₀ (Jc P C u i t) (L P C u i t) :=
  ⟨fun he => he i hi,fun he j hj => h.transfer ht i j hi hj he⟩

theorem Variation.propagate (h : Variation A γ C u)
    (hg : SmoothBundlePath n γ) (hA : PreservesVerticalJ A)
    (J₀ : Coord m →L[ℝ] Coord m) {a : ℝ} (ha : a ∈ timeInterval)
    (hp : LinearAtTime P C u J₀ a) :
    ∀ t ∈ timeInterval, LinearAtTime P C u J₀ t := by
  refine propagateOnInterval isPreconnected_Icc _ ?_ ha hp
  intro t ht
  obtain ⟨i,hi⟩ := P.covers (C u t)
  have near : ∀ᶠ r in 𝓝[timeInterval] t, C u r ∈ (P.chart i).source :=
    (h.horizontal.self_of_nhds.1 t ht) ((P.chart i).open_source.mem_nhds hi)
  have e : ∀ᶠ r in 𝓝[timeInterval] t,
      Preserved J₀ (Jc P C u i t) (L P C u i t) ↔
      Preserved J₀ (Jc P C u i r) (L P C u i r) := by
    apply propagation (B := Bt A γ C u i) (R := Rt A γ C u i) ht
    filter_upwards [self_mem_nhdsWithin,near] with r hr hj
    obtain ⟨hJ,hL⟩ := h.variationAt i hr hj
    exact ⟨h.continuousBt hg i hr hj,hJ,hL,hA i _ ((P.chart i).map_source hj)
      (speed n γ i.1 r)⟩
  filter_upwards [self_mem_nhdsWithin,near,e] with r hr hj he
  exact (h.inOne i ht hi J₀).trans (he.trans (h.inOne i hr hj J₀).symm)

end
end ComplexFiberBundle.Geometry.ParallelTransport.Intrinsic

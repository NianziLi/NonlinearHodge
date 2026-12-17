import ComplexFiberBundle.Geometry.ParallelTransport.RealBracketCondition


/-!
# A parametrized fiber in real charts

Each input uses the inverse of an ordinary real fiber chart.
Near every point of the horizontal family the output in any
real chart admits a smooth extension off the time interval.
The comparison of charts adapts the argument in
HorizontalWirtingerVariation to different source and target charts.
The real derivative of transition maps on vertical vectors intertwines
the vertical complex structures by ComplexBundle.change_J.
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

open private clipTime clipTime_val continuous_clipTime from ComplexFiberBundle.Geometry.ParallelTransport.HorizontalWirtingerVariation

variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S}
variable {P : ComplexBundle n m Y f}

/-- The inverse of a real fiber chart on the slice with fixed base.
The fallback outside the slice never enters a differential. -/
def inverseSlice (P : ComplexBundle n m Y f) {s : S}
    (i : S × Y) (p : FiberAt f s) (v : Coord m) : FiberAt f s := by
  classical
  let x := (P.chart i).symm (chartAt (Coord n) i.1 s,v)
  exact if h : f x = s then ⟨x,h⟩ else p

theorem realParameters (P : ComplexBundle n m Y f) {s : S}
    (i : S × Y) (p : FiberAt f s) (hp : p.val ∈ (P.chart i).source) :
    ∃ D : Set (Coord m),
      IsOpen D ∧ (P.chart i p.val).2 ∈ D ∧ inverseSlice P i p (P.chart i p.val).2 = p ∧
      ∀ v ∈ D, (inverseSlice P i p v).val ∈ (P.chart i).source ∧
        P.chart i (inverseSlice P i p v).val = (chartAt (Coord n) i.1 s,v) := by
  classical
  let e := P.chart i
  let d := chartAt (Coord n) i.1
  let w : Coord m → TotalModel n m := fun v => (d s,v)
  let D := w ⁻¹' e.target
  have hD : IsOpen D :=
    e.open_target.preimage (show Continuous w from continuous_const.prodMk continuous_id)
  have hs : s ∈ P.patch i.1 := p.property ▸ ((P.chart_source i p.val).mp hp).1
  have hfst : (e p.val).1 = d s := (fiber_iff_fixedBaseCoordinate P i hs _ hp).mp p.property
  have hw : w (e p.val).2 = e p.val := Prod.ext hfst.symm rfl
  have hu : (e p.val).2 ∈ D := hw.symm ▸ e.map_source hp
  have eqv (v : Coord m) (hv : v ∈ D) : (inverseSlice P i p v).val = e.symm (w v) := by
    have ht : w v ∈ e.target := hv
    have hf : f (e.symm (w v)) = s :=
      (fiber_iff_fixedBaseCoordinate P i hs _ (e.map_target ht)).mpr
        (congrArg Prod.fst (e.right_inv ht))
    unfold inverseSlice
    dsimp only
    rw [dite_eq_left hf]
  refine ⟨D,hD,hu,?_,?_⟩
  · apply Subtype.ext
    rw [eqv _ hu,hw,e.left_inv hp]
  · intro v hv
    rw [eqv v hv]
    exact ⟨e.map_target hv,e.right_inv hv⟩

/-- Generalizing the chart comparison in horizontalWirtingerVariation
to distinct real source and target charts, with no adapted atlas. -/
theorem realExtension (P : ComplexBundle n m Y f) (i j : S × Y)
    {s : S} (C : FiberAt f s → ℝ → X)
    (hC : SmoothFiberFamily (TotalModel n m)
      (fun q : TransportTime × FiberAt f s => C q.2 q.1.val))
    {D : Set (Coord m)} (hD : IsOpen D) (σ : Coord m → FiberAt f s)
    (hσ : ∀ v ∈ D, (σ v).val ∈ (P.chart i).source ∧
      (P.chart i) (σ v).val = (chartAt (Coord n) i.1 s,v))
    {t : ℝ} (ht : t ∈ timeInterval) {u : Coord m} (hu : u ∈ D)
    (hsrc : C (σ u) t ∈ (P.chart j).source) :
    ∃ G : ℝ × Coord m → Coord m, ContDiffAt ℝ ∞ G (t,u) ∧
      ∀ᶠ q in 𝓝 (t,u), q.1 ∈ timeInterval →
        C (σ q.2) q.1 ∈ (P.chart j).source ∧
        ((P.chart j) (C (σ q.2) q.1)).2 = G q := by
  let e := (P.chart i)
  let w : Coord m → TotalModel n m := fun v => (chartAt (Coord n) i.1 s,v)
  let d := chartAt (TotalModel n m) (σ u).val
  let y := C (σ u) t
  let k := chartAt (TotalModel n m) y
  let τ : TransportTime := ⟨t,ht⟩
  have hw : ContDiff ℝ ∞ w := contDiff_const.prodMk contDiff_id
  have hcoord : e (σ u).val = w u := (hσ u hu).2
  have hinv (v : Coord m) (hv : v ∈ D) : e.symm (w v) = (σ v).val := by
    have eq : e (σ v).val = w v := (hσ v hv).2
    rw [← eq,e.left_inv (hσ v hv).1]
  have htarget : w u ∈ e.target := by
    rw [← hcoord]
    exact e.map_source (hσ u hu).1
  have hval : ContinuousAt (fun v => (σ v).val) u := by
    have hc : ContinuousAt (fun v => e.symm (w v)) u :=
      ContinuousAt.comp (f := w) (g := e.symm)
        (e.symm.continuousAt htarget) hw.continuous.continuousAt
    refine hc.congr ?_
    filter_upwards [hD.mem_nhds hu] with v hv
    simp only [hinv v hv]
  have hσc : ContinuousAt σ u := by
    change Tendsto σ (𝓝 u) (𝓝 (σ u))
    exact tendsto_subtype_rng.mpr hval
  have hL : ContDiffAt ℝ ∞ (fun v => d (e.symm (w v))) u := by
    have hd : ContDiffAt ℝ ∞ (fun z => d (e.symm z)) (w u) := by
      rw [← hcoord]
      exact (P.smooth_coordinates i _ (hσ u hu).1).2
    exact ContDiffAt.comp (f := w) (g := fun z => d (e.symm z))
      u hd hw.contDiffAt
  let B : ℝ × Coord m → ℝ × TotalModel n m :=
    fun q => (q.1,d (e.symm (w q.2)))
  have df : ContDiffAt ℝ ∞ (fun q : ℝ × Coord m => q.1) (t,u) :=
    contDiff_fst.contDiffAt
  have ds : ContDiffAt ℝ ∞ (fun q : ℝ × Coord m => q.2) (t,u) :=
    contDiff_snd.contDiffAt
  have hB : ContDiffAt ℝ ∞ B (t,u) :=
    df.prodMk (ContDiffAt.comp (f := fun q : ℝ × Coord m => q.2)
      (g := fun v => d (e.symm (w v))) (t,u) hL ds)
  have hB0 : B (t,u) = (t,d (σ u).val) := by
    change (t,d (e.symm (w u))) = _
    rw [hinv u hu]
  have htend : Tendsto (fun q : ℝ × Coord m => (clipTime q.1,σ q.2))
      (𝓝 (t,u)) (𝓝 (τ,σ u)) := by
    have hc₁ : ContinuousAt (fun q : ℝ × Coord m => clipTime q.1) (t,u) :=
      ContinuousAt.comp (f := fun q : ℝ × Coord m => q.1) (g := clipTime)
        continuous_clipTime.continuousAt df.continuousAt
    have hc₂ : ContinuousAt (fun q : ℝ × Coord m => σ q.2) (t,u) :=
      ContinuousAt.comp (f := fun q : ℝ × Coord m => q.2) (g := σ)
        hσc ds.continuousAt
    have hc : ContinuousAt (fun q : ℝ × Coord m => (clipTime q.1,σ q.2)) (t,u) :=
      hc₁.prodMk hc₂
    have he : clipTime t = τ := Subtype.ext (clipTime_val ht)
    rw [← he]
    exact hc.tendsto
  obtain ⟨H,hH,hnear⟩ := hC τ (σ u)
  have hpre : ∀ᶠ q in 𝓝 (t,u),
      C (σ q.2) (clipTime q.1).val ∈ k.source ∧
      k (C (σ q.2) (clipTime q.1).val) =
        H ((clipTime q.1).val,d (σ q.2).val) :=
    htend.eventually hnear
  have hH' : ContDiffAt ℝ ∞ H (B (t,u)) := by
    rw [hB0]
    exact hH
  have hcomp : ContDiffAt ℝ ∞ (fun q => H (B q)) (t,u) :=
    ContDiffAt.comp (f := B) (g := H) (t,u) hH' hB
  have hy : y ∈ k.source := hnear.self_of_nhds.1
  have heval : H (B (t,u)) = k y := by
    rw [hB0]
    exact hnear.self_of_nhds.2.symm
  have htar : H (B (t,u)) ∈ k.target := by
    rw [heval]
    exact k.map_source hy
  let e' := P.chart j
  have hout : ContDiffAt ℝ ∞ (fun z => e' (k.symm z)) (H (B (t,u))) := by
    rw [heval]
    exact (P.smooth_coordinates j y hsrc).1
  have htot : ContDiffAt ℝ ∞ (fun q => e' (k.symm (H (B q)))) (t,u) :=
    ContDiffAt.comp (f := fun q => H (B q)) (g := fun z => e' (k.symm z))
      (t,u) hout hcomp
  have hmem : k.symm (H (B (t,u))) ∈ e'.source := by
    rw [heval,k.left_inv hy]
    exact hsrc
  have hc : ContinuousAt (fun q => k.symm (H (B q))) (t,u) :=
    ContinuousAt.comp (f := fun q : ℝ × Coord m => H (B q)) (g := k.symm)
      (k.symm.continuousAt htar) hcomp.continuousAt
  have hstay : ∀ᶠ q in 𝓝 (t,u), k.symm (H (B q)) ∈ e'.source :=
    hc.preimage_mem_nhds (e'.open_source.mem_nhds hmem)
  have hDnear : ∀ᶠ q in 𝓝 (t,u), q.2 ∈ D :=
    ds.continuousAt.preimage_mem_nhds (hD.mem_nhds hu)
  refine ⟨fun q => (e' (k.symm (H (B q)))).2,?_,?_⟩
  · exact ContDiffAt.comp
      (f := fun q : ℝ × Coord m => e' (k.symm (H (B q))))
      (g := fun z : TotalModel n m => z.2) (t,u) contDiff_snd.contDiffAt htot
  · filter_upwards [hpre,hstay,hDnear] with q hq hs hd
    intro htq
    rw [clipTime_val htq] at hq
    have eq : k.symm (H (B q)) = C (σ q.2) q.1 := by
      change k.symm (H (q.1,d (e.symm (w q.2)))) = _
      rw [hinv q.2 hd,← hq.2,k.left_inv hq.1]
    rw [eq] at hs
    exact ⟨hs,congrArg (fun x => (e' x).2) eq.symm⟩

def Z (P : ComplexBundle n m Y f) (C : Coord m → ℝ → X)
    (i : S × Y) (t : ℝ) (v : Coord m) : Coord m := (P.chart i (C v t)).2

def L (P : ComplexBundle n m Y f) (C : Coord m → ℝ → X)
    (u : Coord m) (i : S × Y) (t : ℝ) := fderiv ℝ (Z P C i t) u

def Jc (P : ComplexBundle n m Y f) (C : Coord m → ℝ → X)
    (u : Coord m) (i : S × Y) (t : ℝ) := P.J i (P.chart i (C u t))

/-- The two properties of a smooth variation used below.
They will be proved for the actual horizontal transport. -/
structure Variation (A : OneZeroConnection P) (γ : ℝ → S)
    (C : Coord m → ℝ → X) (u : Coord m) : Prop where
  horizontal : ∀ᶠ v in 𝓝 u, IsHorizontalOn A γ timeInterval (C v)
  extensionAt : ∀ i, ∀ t ∈ timeInterval, C u t ∈ (P.chart i).source →
    ∃ G : ℝ × Coord m → Coord m, ContDiffAt ℝ ∞ G (t,u) ∧
      ∀ᶠ q in 𝓝 (t,u), q.1 ∈ timeInterval →
        C q.2 q.1 ∈ (P.chart i).source ∧ Z P C i q.1 q.2 = G q

variable {A : OneZeroConnection P} {γ : ℝ → S} {C : Coord m → ℝ → X} {u : Coord m}

theorem Variation.slice (h : Variation A γ C u) (i : S × Y)
    {t : ℝ} (ht : t ∈ timeInterval) (hi : C u t ∈ (P.chart i).source) :
    HasFDerivAt (fun y => P.chart i (C y t))
      ((0 : Coord m →L[ℝ] Coord n).prod (L P C u i t)) u ∧
    ∀ᶠ v in 𝓝 u, C v t ∈ (P.chart i).source := by
  obtain ⟨G,hG,he⟩ := h.extensionAt i t ht hi
  have e : ∀ᶠ v in 𝓝 u, C v t ∈ (P.chart i).source ∧
      Z P C i t v = G (t,v) :=
    ((continuousAt_const (y := t)).prodMk continuousAt_id).tendsto.eventually
      (he.mono fun q hq => show q.1 ∈ timeInterval → _ from hq) |>.mono fun v hv => hv ht
  have d : DifferentiableAt ℝ (Z P C i t) u :=
    ((hG.differentiableAt (by simp)).comp u
      (differentiableAt_const t |>.prodMk differentiableAt_id)).congr_of_eventuallyEq
        (e.mono fun _ hv => hv.2)
  refine ⟨?_,e.mono fun _ hv => hv.1⟩
  apply ((hasFDerivAt_const (𝕜 := ℝ) (chartAt (Coord n) i.1 (γ t)) u).prodMk
    d.hasFDerivAt).congr_of_eventuallyEq
  filter_upwards [e,h.horizontal] with v hv hh
  have hf := (hh.2 t ht).1
  exact Prod.ext (by rw [P.chart_eq i _ hv.1,hf]) rfl

theorem Variation.change (h : Variation A γ C u)
    {t : ℝ} (ht : t ∈ timeInterval) (i j : S × Y)
    (hi : C u t ∈ (P.chart i).source) (hj : C u t ∈ (P.chart j).source)
    (v : Coord m) :
    transitionD (P.chart i) (P.chart j) (C u t) (0,L P C u i t v) =
      (0,L P C u j t v) := by
  obtain ⟨di,near⟩ := h.slice i ht hi
  have dj := (h.slice j ht hj).1
  have d := (adaptedChangeHasDerivative P i j _ hi hj).comp u di
  have eq : (fun y => P.chart j (C y t)) =ᶠ[𝓝 u]
      (fun z => P.chart j ((P.chart i).symm z)) ∘ (fun y => P.chart i (C y t)) := by
    filter_upwards [near] with y hy
    exact congrArg (fun x => P.chart j x) ((P.chart i).left_inv hy).symm
  exact DFunLike.congr_fun ((d.congr_of_eventuallyEq eq).unique dj) v

theorem Variation.transfer (h : Variation A γ C u)
    {t : ℝ} (ht : t ∈ timeInterval) (i j : S × Y)
    (hi : C u t ∈ (P.chart i).source) (hj : C u t ∈ (P.chart j).source)
    {J₀ : Coord m →L[ℝ] Coord m} (hp : Preserved J₀ (Jc P C u i t) (L P C u i t)) :
    Preserved J₀ (Jc P C u j t) (L P C u j t) := by
  intro v
  have e := P.change_J i j (C u t) hi hj (L P C u i t v)
  change transitionD _ _ _ (0,Jc P C u i t (L P C u i t v)) =
    (0,Jc P C u j t ((transitionD (P.chart i) (P.chart j) (C u t)
      (0,L P C u i t v)).2)) at e
  rw [hp,h.change ht i j hi hj,h.change ht i j hi hj] at e
  exact congrArg Prod.snd e.symm

end
end ComplexFiberBundle.Geometry.ParallelTransport.Intrinsic

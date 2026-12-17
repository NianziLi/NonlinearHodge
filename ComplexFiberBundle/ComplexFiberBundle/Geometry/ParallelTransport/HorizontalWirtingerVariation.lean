import ComplexFiberBundle.Geometry.ParallelTransport.SmoothHorizontalTransport
import ComplexFiberBundle.Geometry.ParallelTransport.WirtingerEvolution
import ComplexFiberBundle.Geometry.ParallelTransport.AdaptedHorizontalField

/-!
Li–Sheng, Connections, metrics and Higgs fields on complex fiber bundles,
arXiv:2602.13838v3, §3.2, proof of Lemma 3.15, equation dbarz_ODE.

The library uses n for the base dimension and m for the fiber dimension.
Completeness supplies horizontal lifts from time zero. Smooth horizontal
transport supplies their jointly smooth dependence at an arbitrary starting
time. We restrict that transport to the given adapted coordinates and use
compactness to obtain a common initial neighborhood.

The adapted chart can cross multiple real bundle trivializations. Its
horizontal field was derived by changing the actual horizontal tangent
in AdaptedHorizontalField. The final calculation differentiates the
transport in these same adapted coordinates, including at the endpoints.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open NzLean.HolomorphicConnections.RealBundleTransport
open NzLean.HolomorphicConnections.Definition310 (timeInterval)

namespace ComplexFiberBundle.Geometry.ParallelTransport

noncomputable section

open Wirtinger (dz dbar)

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/-- A retraction used to pull back neighborhood statements from the time
subtype. Smooth representatives themselves are defined in real time. -/
private def clipTime (t : ℝ) : TransportTime :=
  ⟨max 0 (min 1 t),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

private theorem clipTime_val {t : ℝ} (ht : t ∈ timeInterval) :
    (clipTime t).val = t :=
  (max_eq_right (le_min zero_le_one ht.1)).trans (min_eq_right ht.2)

private theorem continuous_clipTime : Continuous clipTime := by
  have h : Continuous (fun t : ℝ => max 0 (min 1 t)) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact h.subtype_mk (fun t => (clipTime t).property)

/-- A neighborhood of a compact time segment times one initial value
contains the segment times a common open neighborhood of that value. -/
private theorem uniformTube {E : Type*} [TopologicalSpace E] {a b : ℝ} {x : E}
    (Q : ℝ × E → Prop)
    (h : ∀ t ∈ Icc a b, ∀ᶠ q in 𝓝 (t,x), Q q) :
    ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ ∀ t ∈ Icc a b, ∀ y ∈ V, Q (t,y) := by
  have hprod : Icc a b ×ˢ ({x} : Set E) ⊆ interior {q | Q q} := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    have e : y = x := hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr (h t ht)
  have restrictTube {U : Set ℝ} {W : Set E}
      (hUW : U ×ˢ W ⊆ interior {q | Q q}) (hI : Icc a b ⊆ U)
      (hx : ({x} : Set E) ⊆ W) :
      x ∈ W ∧ ∀ t ∈ Icc a b, ∀ y ∈ W, Q (t,y) := by
    refine ⟨hx (Set.mem_singleton x),?_⟩
    intro t ht y hy
    exact interior_subset (hUW (show (t,y) ∈ U ×ˢ W from ⟨hI ht,hy⟩))
  obtain ⟨U,V,hU,hV,h₁,h₂,hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior hprod
  refine ⟨_,?_,restrictTube hUV (by assumption) (by assumption)⟩
  assumption

universe u

variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S}

/-- The actual horizontal curve selected together with the transport
family of smoothHorizontalTransport. -/
def chosenHorizontalCurve (P : ComplexBundle n m Y f) (A : OneZeroConnection P)
    (hA : CompleteConnection A) (γ : ℝ → S) (hγ : SmoothBundlePath n γ)
    (a : TransportTime) (p : FiberAt f (γ a.val)) : ℝ → X :=
  Classical.choose ((Classical.choose_spec
    (smoothHorizontalTransport P A hA γ hγ)).1 a p)

private theorem chosenHorizontalCurve_spec (P : ComplexBundle n m Y f)
    (A : OneZeroConnection P) (hA : CompleteConnection A)
    (γ : ℝ → S) (hγ : SmoothBundlePath n γ) (a : TransportTime) :
    (∀ x : FiberAt f (γ a.val),
      chosenHorizontalCurve P A hA γ hγ a x a.val = x.val ∧
      SmoothTotal P (chosenHorizontalCurve P A hA γ hγ a x) ∧
      IsHorizontalOn A γ timeInterval (chosenHorizontalCurve P A hA γ hγ a x)) ∧
    SmoothFiberFamily (TotalModel n m)
      (fun q : TransportTime × FiberAt f (γ a.val) =>
        chosenHorizontalCurve P A hA γ hγ a q.2 q.1.val) := by
  let h := smoothHorizontalTransport P A hA γ hγ
  let T := Classical.choose h
  have hs := Classical.choose_spec h
  let C := chosenHorizontalCurve P A hA γ hγ a
  have hc (x : FiberAt f (γ a.val)) :
      C x a.val = x.val ∧ SmoothTotal P (C x) ∧
      IsHorizontalOn A γ timeInterval (C x) ∧
      ∀ t : TransportTime, (T a t x).val = C x t.val :=
    Classical.choose_spec (hs.1 a x)
  refine ⟨fun x => ⟨(hc x).1,(hc x).2.1,(hc x).2.2.1⟩,?_⟩
  have he : (fun q : TransportTime × FiberAt f (γ a.val) => C q.2 q.1.val) =
      (fun q => (T a q.1 q.2).val) := by
    funext q
    exact ((hc q.2).2.2.2 q.1).symm
  change SmoothFiberFamily (TotalModel n m)
    (fun q : TransportTime × FiberAt f (γ a.val) => C q.2 q.1.val)
  rw [he]
  exact hs.2.1 a

/-- Inverse adapted coordinates on the initial fiber, extended arbitrarily
outside their open domain. All subsequent conclusions use the open slice. -/
private theorem fiberParameters {P : ComplexBundle n m Y f} (K : AdaptedBundleChart P)
    {s : S} (p : FiberAt f s) (hp : p.val ∈ K.total.source) :
    ∃ (D : Set (Coord m)) (σ : Coord m → FiberAt f s),
      IsOpen D ∧ (K.total p.val).2 ∈ D ∧ σ (K.total p.val).2 = p ∧
      ∀ v ∈ D, (σ v).val ∈ K.total.source ∧
        K.total (σ v).val = (K.base s,v) := by
  classical
  let e := K.total
  let d := K.base
  let w : Coord m → TotalModel n m := fun v => (d s,v)
  let D := w ⁻¹' e.target
  have hD : IsOpen D :=
    e.open_target.preimage (show Continuous w from continuous_const.prodMk continuous_id)
  have hps : f p.val = s := p.property
  have hfst : (e p.val).1 = d s :=
    (K.projection p.val hp).trans (congrArg d hps)
  have hw : w (e p.val).2 = e p.val := Prod.ext hfst.symm rfl
  have hu : (e p.val).2 ∈ D := by
    change w (e p.val).2 ∈ e.target
    rw [hw]
    exact e.map_source hp
  have hs : s ∈ d.source := by
    rw [← hps]
    exact K.base_source p.val hp
  have hf (v : Coord m) (hv : v ∈ D) : f (e.symm (w v)) = s :=
    K.sliceFiber hs (v := v) hv
  let σ : Coord m → FiberAt f s := fun v =>
    if hv : v ∈ D then ⟨e.symm (w v),hf v hv⟩ else p
  have eqv (v : Coord m) (hv : v ∈ D) : (σ v).val = e.symm (w v) := by
    simp only [σ,dif_pos hv]
  refine ⟨D,σ,hD,hu,?_,?_⟩
  · apply Subtype.ext
    change (σ (e p.val).2).val = p.val
    rw [eqv _ hu,hw,e.left_inv hp]
  · intro v hv
    change (σ v).val ∈ e.source ∧ e (σ v).val = w v
    rw [eqv v hv]
    have ht : w v ∈ e.target := hv
    exact ⟨e.map_target ht,e.right_inv ht⟩

/-- Change the input and output coordinates in the joint smoothness
statement. The resulting ambient representative agrees with the transported
fiber coordinates, and nearby trajectories remain in the supplied chart. -/
private theorem chartExtension {P : ComplexBundle n m Y f} (K : AdaptedBundleChart P)
    {s : S} (C : FiberAt f s → ℝ → X)
    (hC : SmoothFiberFamily (TotalModel n m)
      (fun q : TransportTime × FiberAt f s => C q.2 q.1.val))
    {D : Set (Coord m)} (hD : IsOpen D) (σ : Coord m → FiberAt f s)
    (hσ : ∀ v ∈ D, (σ v).val ∈ K.total.source ∧
      K.total (σ v).val = (K.base s,v))
    {t : ℝ} (ht : t ∈ timeInterval) {u : Coord m} (hu : u ∈ D)
    (hsrc : C (σ u) t ∈ K.total.source) :
    ∃ G : ℝ × Coord m → Coord m, ContDiffAt ℝ ∞ G (t,u) ∧
      ∀ᶠ q in 𝓝 (t,u), q.1 ∈ timeInterval →
        C (σ q.2) q.1 ∈ K.total.source ∧
        (K.total (C (σ q.2) q.1)).2 = G q := by
  let e := K.total
  let w : Coord m → TotalModel n m := fun v => (K.base s,v)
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
      exact (K.smooth_coordinates _ (hσ u hu).1).2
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
  have hout : ContDiffAt ℝ ∞ (fun z => e (k.symm z)) (H (B (t,u))) := by
    rw [heval]
    exact (K.smooth_coordinates y hsrc).1
  have htot : ContDiffAt ℝ ∞ (fun q => e (k.symm (H (B q)))) (t,u) :=
    ContDiffAt.comp (f := fun q => H (B q)) (g := fun z => e (k.symm z))
      (t,u) hout hcomp
  have hmem : k.symm (H (B (t,u))) ∈ e.source := by
    rw [heval,k.left_inv hy]
    exact hsrc
  have hc : ContinuousAt (fun q => k.symm (H (B q))) (t,u) :=
    ContinuousAt.comp (f := fun q : ℝ × Coord m => H (B q)) (g := k.symm)
      (k.symm.continuousAt htar) hcomp.continuousAt
  have hstay : ∀ᶠ q in 𝓝 (t,u), k.symm (H (B q)) ∈ e.source :=
    hc.preimage_mem_nhds (e.open_source.mem_nhds hmem)
  have hDnear : ∀ᶠ q in 𝓝 (t,u), q.2 ∈ D :=
    ds.continuousAt.preimage_mem_nhds (hD.mem_nhds hu)
  refine ⟨fun q => (e (k.symm (H (B q)))).2,?_,?_⟩
  · exact ContDiffAt.comp
      (f := fun q : ℝ × Coord m => e (k.symm (H (B q))))
      (g := fun z : TotalModel n m => z.2) (t,u) contDiff_snd.contDiffAt htot
  · filter_upwards [hpre,hstay,hDnear] with q hq hs hd
    intro htq
    rw [clipTime_val htq] at hq
    have eq : k.symm (H (B q)) = C (σ q.2) q.1 := by
      change k.symm (H (q.1,d (e.symm (w q.2)))) = _
      rw [hinv q.2 hd,← hq.2,k.left_inv hq.1]
    rw [eq] at hs
    exact ⟨hs,congrArg (fun x => (e x).2) eq.symm⟩

/-- Antiholomorphic initial-value variation of horizontal parallel transport.
The chart hypothesis concerns the reference trajectory alone. The conclusion
constructs the common initial neighborhood and identifies its points in the
actual initial fiber. The final clauses give P(a) = I, W(a) = 0, the coupled
Wirtinger equation, and the right derivative of W at a. -/
theorem horizontalWirtingerVariation (P : ComplexBundle n m Y f)
    (A : OneZeroConnection P) (hA : CompleteConnection A)
    (γ : ℝ → S) (hγ : SmoothBundlePath n γ)
    (a b : TransportTime) (hab : a.val < b.val)
    (p : FiberAt f (γ a.val)) (K : AdaptedBundleChart P)
    (hchart : ∀ t ∈ Icc a.val b.val,
      chosenHorizontalCurve P A hA γ hγ a p t ∈ K.total.source) :
    ∃ (V : Set (Coord m)) (σ : Coord m → FiberAt f (γ a.val)),
      let J := Icc a.val b.val
      let c := fun u => chosenHorizontalCurve P A hA γ hγ a (σ u)
      let Z := fun (t : ℝ) (u : Coord m) => (K.total (c u t)).2
      let F := horizontalField A K γ
      IsOpen V ∧ (K.total p.val).2 ∈ V ∧ σ (K.total p.val).2 = p ∧
      (∀ u ∈ V,
        (σ u).val ∈ K.total.source ∧
        K.total (σ u).val = (K.base (γ a.val),u) ∧
        c u a.val = (σ u).val ∧ SmoothTotal P (c u) ∧
        IsHorizontalOn A γ timeInterval (c u) ∧ Z a.val u = u ∧
        ∀ t ∈ J, c u t ∈ K.total.source ∧
          K.total (c u t) = (K.base (γ t),Z t u) ∧
          HasDerivWithinAt (fun r => K.base (γ r))
            (baseChartVelocity K.base γ t) J t ∧
          DifferentiableAt ℝ (F t) (Z t u) ∧
          HasDerivWithinAt (fun r => Z r u) (F t (Z t u)) J t) ∧
      (∀ t ∈ J, ∀ u ∈ V, Wirtinger.SmoothExtension Z J t u) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × Coord m => Z q.1 q.2) (J ×ˢ V) ∧
      ∀ u ∈ V,
        (∀ v, dz (Z a.val) u v = v ∧ dbar (Z a.val) u v = 0) ∧
        (∀ t ∈ J, ∀ v,
          HasDerivWithinAt (fun r => dbar (Z r) u v)
            (dz (F t) (Z t u) (dbar (Z t) u v) +
             dbar (F t) (Z t u) (star (dz (Z t) u (star v)))) J t) ∧
        ∀ v, HasDerivWithinAt (fun r => dbar (Z r) u v)
          (dbar (F a.val) u v) (Ici a.val) a.val := by
  let J := Icc a.val b.val
  have ha : a.val ∈ J := ⟨le_rfl,hab.le⟩
  have inTime : J ⊆ timeInterval := by
    intro t ht
    exact ⟨le_trans a.property.1 ht.1,le_trans ht.2 b.property.2⟩
  let C := chosenHorizontalCurve P A hA γ hγ a
  obtain ⟨hC,hfamily⟩ := chosenHorizontalCurve_spec P A hA γ hγ a
  have hp : p.val ∈ K.total.source := by
    have h := hchart a.val ha
    rw [(hC p).1] at h
    exact h
  obtain ⟨D,σ,hD,hu₀,hσ₀,hσ⟩ := fiberParameters K p hp
  let u₀ := (K.total p.val).2
  let c : Coord m → ℝ → X := fun u => C (σ u)
  let Z : ℝ → Coord m → Coord m := fun t u => (K.total (c u t)).2
  let F := horizontalField A K γ
  have localZ (t : ℝ) (ht : t ∈ J) (u : Coord m) (hu : u ∈ D)
      (hin : c u t ∈ K.total.source) :
      ∃ G : ℝ × Coord m → Coord m, ContDiffAt ℝ ∞ G (t,u) ∧
        ∀ᶠ q in 𝓝 (t,u), q.1 ∈ timeInterval →
          c q.2 q.1 ∈ K.total.source ∧ Z q.1 q.2 = G q :=
    chartExtension K C hfamily hD σ hσ (inTime ht) hu hin
  let Q : ℝ × Coord m → Prop := fun q =>
    q.2 ∈ D ∧ (q.1 ∈ timeInterval → c q.2 q.1 ∈ K.total.source)
  have hQ (t : ℝ) (ht : t ∈ J) : ∀ᶠ q in 𝓝 (t,u₀), Q q := by
    have hin : c u₀ t ∈ K.total.source := by
      change C (σ (K.total p.val).2) t ∈ K.total.source
      rw [hσ₀]
      exact hchart t ht
    obtain ⟨G,hG,he⟩ := localZ t ht u₀ hu₀ hin
    have hs : ContinuousAt (fun q : ℝ × Coord m => q.2) (t,u₀) :=
      continuous_snd.continuousAt
    have hd : ∀ᶠ q in 𝓝 (t,u₀), q.2 ∈ D :=
      hs.preimage_mem_nhds (hD.mem_nhds hu₀)
    filter_upwards [he,hd] with q hq hqd
    exact ⟨hqd,fun hr => (hq hr).1⟩
  obtain ⟨V,hV,hV₀,hTube⟩ :=
    uniformTube (a := a.val) (b := b.val) (x := u₀) Q hQ
  have hsub : V ⊆ D := by
    intro u hu
    exact (hTube a.val ha u hu).1
  have stay (t : ℝ) (ht : t ∈ J) (u : Coord m) (hu : u ∈ V) :
      c u t ∈ K.total.source :=
    (hTube t ht u hu).2 (inTime ht)
  have initial (u : Coord m) (hu : u ∈ V) : Z a.val u = u :=
    (congrArg (fun x => (K.total x).2) (hC (σ u)).1).trans
      (congrArg Prod.snd (hσ u (hsub hu)).2)
  have hext (t : ℝ) (ht : t ∈ J) (u : Coord m) (hu : u ∈ V) :
      Wirtinger.SmoothExtension Z J t u := by
    obtain ⟨G,hG,he⟩ := localZ t ht u (hsub hu) (stay t ht u hu)
    refine ⟨G,hG,?_⟩
    filter_upwards [he] with q hq
    intro hr
    exact (hq (inTime hr)).2
  have ode (t : ℝ) (ht : t ∈ J) (u : Coord m) (hu : u ∈ V) :
      (K.total (c u t)).1 = K.base (γ t) ∧
      HasDerivWithinAt (fun r => K.base (γ r)) (baseChartVelocity K.base γ t) J t ∧
      DifferentiableAt ℝ (F t) (Z t u) ∧
      HasDerivWithinAt (fun r => Z r u) (F t (Z t u)) J t := by
    have h := adaptedChartEquation A K (γ := γ) (c := c u) (t := t)
      hγ (hC (σ u)).2.2 (inTime ht) (stay t ht u hu)
    exact ⟨h.1,h.2.1.mono inTime,h.2.2.1,h.2.2.2.mono inTime⟩
  refine ⟨V,σ,hV,hV₀,hσ₀,?_,hext,?_⟩
  · intro u hu
    refine ⟨(hσ u (hsub hu)).1,(hσ u (hsub hu)).2,(hC (σ u)).1,
      (hC (σ u)).2.1,(hC (σ u)).2.2,initial u hu,?_⟩
    intro t ht
    have h := ode t ht u hu
    exact ⟨stay t ht u hu,Prod.ext h.1 rfl,h.2⟩
  · exact Wirtinger.evolution (Z := Z) (F := F) hab hV hext initial
      (fun t ht u hu => (ode t ht u hu).2.2)

end

end ComplexFiberBundle.Geometry.ParallelTransport

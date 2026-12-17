import ComplexFiberBundle.Geometry.HolomorphicConnections.LocalRadialProducts

noncomputable section

open Filter Set
open scoped Classical Topology Manifold ContDiff
namespace ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent.ProductCharts

variable {B S Y X : Type*} [TopologicalSpace S] [TopologicalSpace Y]
    [TopologicalSpace X]

/- Li–Sheng, Proposition 2.24. The radial construction in
smoothRadialTransportCharts gives an equivalence of subtypes. Its
projection and continuity clauses give a partial homeomorphism on the
ambient spaces in base coordinates. The remaining smooth and complex
coordinate comparisons are separate from this topological construction. -/
theorem productChartOfEquiv [TopologicalSpace B]
    (β : OpenPartialHomeomorph S B) (f : X → S)
    (onto : Function.Surjective f) (b : S) (hb : b ∈ β.source)
    (op : IsOpen (f ⁻¹' β.source))
    (e : (β.source × Y) ≃ ↥(f ⁻¹' β.source))
    (proj : ∀ p, f (e p).val = p.1.val)
    (ce : Continuous e) (ci : Continuous e.symm) :
    ∃ T : OpenPartialHomeomorph (B × Y) X,
      T.source = β.target ×ˢ (univ : Set Y) ∧
      T.target = f ⁻¹' β.source ∧
      (∀ (s : β.source) (y : Y), T (β s.val,y) = (e (s,y)).val) ∧
      (∀ x : ↥(f ⁻¹' β.source),
        T.symm x.val = (β (f x.val),(e.symm x).2)) ∧
      ∀ p ∈ T.source, f (T p) = β.symm p.1 := by
  let D := β.target ×ˢ (univ : Set Y)
  let W := f ⁻¹' β.source
  obtain ⟨x₀,h₀⟩ := onto b
  have hx₀ : x₀ ∈ W := by
    change f x₀ ∈ β.source
    rw [h₀]
    exact hb
  let j : D → β.source × Y := fun p =>
    (⟨β.symm p.val.1,β.map_target p.property.1⟩,p.val.2)
  let k : β.source × Y → B × Y := fun q => (β q.1.val,q.2)
  have hk (q : β.source × Y) : k q ∈ D :=
    ⟨β.map_source q.1.property,mem_univ _⟩
  have kj (p : D) : k (j p) = p.val :=
    Prod.ext (β.right_inv p.property.1) rfl
  have jk (q : β.source × Y) : j ⟨k q,hk q⟩ = q :=
    Prod.ext (Subtype.ext (β.left_inv q.1.property)) rfl
  have cj : Continuous j := by
    have cp : Continuous (fun p : D => p.val.1) := continuous_subtype_val.fst
    have cs : Continuous (fun p : D => β.symm p.val.1) :=
      β.symm.continuousOn.comp_continuous cp (fun p => p.property.1)
    have c₁ : Continuous (fun p : D => (j p).1) :=
      cs.subtype_mk (fun p => β.map_target p.property.1)
    exact c₁.prodMk continuous_subtype_val.snd
  have ck : Continuous k := by
    have cp : Continuous (fun q : β.source × Y => q.1.val) :=
      continuous_subtype_val.comp continuous_fst
    exact (β.continuousOn.comp_continuous cp (fun q => q.1.property)).prodMk
      continuous_snd
  let F : B × Y → X := fun p =>
    if hp : p ∈ D then (e (j ⟨p,hp⟩)).val else x₀
  let G : X → B × Y := fun x =>
    if hx : x ∈ W then k (e.symm ⟨x,hx⟩) else k (e.symm ⟨x₀,hx₀⟩)
  have out (p : D) : F p.val = (e (j p)).val := by
    unfold F
    rw [dif_pos p.property]
  have ret (x : W) : G x.val = k (e.symm x) := by
    unfold G
    rw [dif_pos x.property]
  have mf (p : D) : F p.val ∈ W := by
    rw [out p]
    exact (e (j p)).property
  have mg (x : W) : G x.val ∈ D := by
    rw [ret x]
    exact hk _
  have gf (p : D) : G (F p.val) = p.val := by
    rw [out p,ret (e (j p)),e.symm_apply_apply]
    exact kj p
  have fg (x : W) : F (G x.val) = x.val := by
    rw [ret x]
    have he := out ⟨k (e.symm x),hk (e.symm x)⟩
    rw [jk,e.apply_symm_apply] at he
    exact he
  have cf : ContinuousOn F D := by
    rw [continuousOn_iff_continuous_restrict]
    have he : D.domRestrict F = fun p : D => (e (j p)).val := funext out
    rw [he]
    exact continuous_subtype_val.comp (ce.comp cj)
  have cg : ContinuousOn G W := by
    rw [continuousOn_iff_continuous_restrict]
    have he : W.domRestrict G = fun x : W => k (e.symm x) := funext ret
    rw [he]
    exact ck.comp ci
  let T : OpenPartialHomeomorph (B × Y) X :=
    { toFun := F
      invFun := G
      source := D
      target := W
      map_source' := fun p hp => mf ⟨p,hp⟩
      map_target' := fun x hx => mg ⟨x,hx⟩
      left_inv' := fun p hp => gf ⟨p,hp⟩
      right_inv' := fun x hx => fg ⟨x,hx⟩
      open_source := β.open_target.prod isOpen_univ
      open_target := op
      continuousOn_toFun := cf
      continuousOn_invFun := cg }
  refine ⟨T,rfl,rfl,?_,?_,?_⟩
  · intro s y
    have he := out ⟨k (s,y),hk (s,y)⟩
    rw [jk] at he
    exact he
  · intro x
    have he := proj (e.symm x)
    rw [e.apply_symm_apply] at he
    refine (ret x).trans ?_
    exact Prod.ext (congrArg β he.symm) rfl
  · intro p hp
    exact (congrArg f (out ⟨p,hp⟩)).trans (proj (j ⟨p,hp⟩))

end ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent.ProductCharts
end

noncomputable section

open Filter Set
open scoped Classical Topology Manifold ContDiff
open NzLean.HolomorphicConnections.RealBundleTransport
open ComplexFiberBundle.Geometry.ParallelTransport (FiberAt)
open ComplexFiberBundle.Geometry.ParallelTransport.Intrinsic (Lifting j0 FiberHolomorphic)

namespace ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent.ProductCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u

/- Li–Sheng, Proposition 2.24, converse. Pass from the smooth radial
transport equivalences of the actual level sets to ambient product
charts. The smooth extensions are retained in both directions, and
both maps on each fiber intertwine the given vertical complex structures.
The comparison with holomorphic projection coordinates and the passage
between the two connection models remain separate. -/

private lemma openRetraction {Z : Type*} [TopologicalSpace Z]
    {U : Set Z} (ho : IsOpen U) (a : U) :
    ∃ r : Z → U, ∀ z ∈ U, (r z).val = z ∧ ContinuousAt r z := by
  let g := fun z : Z => if z ∈ U then z else a.val
  have hg (z : Z) : g z ∈ U := by
    by_cases h : z ∈ U
    · simpa only [g,if_pos h] using h
    · simpa only [g,if_neg h] using a.property
  refine ⟨fun z => ⟨g z,hg z⟩,?_⟩
  intro z hz
  have eq : g =ᶠ[𝓝 z] id := by
    filter_upwards [ho.eventually_mem hz] with w hw
    exact if_pos hw
  have c : ContinuousAt g z := continuousAt_id.congr_of_eventuallyEq eq
  refine ⟨eq.self_of_nhds,?_⟩
  rw [ContinuousAt,nhds_subtype_eq_comap,tendsto_comap_iff]
  exact c

variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S} {b : S}

lemma bundleProjectionContinuous (P : ComplexBundle n m Y f) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let a := f x
  have hx : x ∈ (P.triv a).source := by
    rw [P.triv_source]
    exact P.mem_patch a
  have h : ContinuousAt (fun y => (P.triv a y).1) x :=
    (P.triv a).continuousAt hx |>.fst
  apply h.congr_of_eventuallyEq
  filter_upwards [(P.triv a).open_source.eventually_mem hx] with y hy
  rw [P.triv_source] at hy
  exact (P.triv_proj a y hy).symm

/-- Smooth extensions in the total-space charts, with the common
reference fiber represented by its actual inclusion into X. -/
def AmbientSmooth (m : ℕ) [ChartedSpace (TotalModel n m) X]
    (T : OpenPartialHomeomorph (Coord n × FiberAt f b) X) : Prop :=
  (∀ p ∈ T.source, ∃ H : Coord n × TotalModel n m → TotalModel n m,
    ContDiffAt ℝ ∞ H (p.1,chartAt (TotalModel n m) p.2.val p.2.val) ∧
    ∀ᶠ q in 𝓝 p, chartAt (TotalModel n m) (T p) (T q) =
      H (q.1,chartAt (TotalModel n m) p.2.val q.2.val)) ∧
  ∀ x ∈ T.target, ∃ K : TotalModel n m → Coord n × TotalModel n m,
    ContDiffAt ℝ ∞ K (chartAt (TotalModel n m) x x) ∧
    ∀ᶠ y in 𝓝 x,
      ((T.symm y).1,chartAt (TotalModel n m) (T.symm x).2.val (T.symm y).2.val) =
        K (chartAt (TotalModel n m) x y)

lemma ambientSmoothOfRadialEquiv (P : ComplexBundle n m Y f)
    (B : LocalRadial.CoordinateBall n S)
    (e : (B.chart.source × FiberAt f b) ≃ LocalRadial.Above f B.chart.source)
    (sm : LocalRadial.SmoothOver (m := m) B e)
    (T : OpenPartialHomeomorph (Coord n × FiberAt f b) X)
    (ts : T.source = B.chart.target ×ˢ (univ : Set (FiberAt f b)))
    (tt : T.target = f ⁻¹' B.chart.source)
    (out : ∀ (s : B.chart.source) (y : FiberAt f b),
      T (B.chart s.val,y) = (e (s,y)).val)
    (ret : ∀ x : LocalRadial.Above f B.chart.source,
      T.symm x.val = (B.chart (f x.val),(e.symm x).2)) :
    AmbientSmooth m T := by
  obtain ⟨r,hr⟩ := openRetraction B.chart.open_source ⟨B.center,B.center_mem⟩
  let g := fun q : Coord n × FiberAt f b => (r (B.chart.symm q.1),q.2)
  have inside (p : Coord n × FiberAt f b) (hp : p ∈ T.source) :
      p.1 ∈ B.chart.target := by
    rw [ts] at hp
    exact hp.1
  have base (p : Coord n × FiberAt f b) (hp : p ∈ T.source) :
      B.chart (g p).1.val = p.1 := by
    have ht := inside p hp
    change B.chart (r (B.chart.symm p.1)).val = p.1
    rw [(hr _ (B.chart.map_target ht)).1,B.chart.right_inv ht]
  have eval (p : Coord n × FiberAt f b) (hp : p ∈ T.source) :
      T p = (e (g p)).val := by
    have h := out (g p).1 (g p).2
    rw [base p hp] at h
    exact h
  constructor
  · intro p hp
    have ht := inside p hp
    have c : ContinuousAt (fun q : Coord n × FiberAt f b => B.chart.symm q.1) p :=
      (B.chart.symm.continuousAt ht).comp (x := p) continuousAt_fst
    have cg : ContinuousAt g p :=
      ((hr _ (B.chart.map_target ht)).2.comp (f := fun q : Coord n × FiberAt f b =>
        B.chart.symm q.1) c).prodMk continuousAt_snd
    obtain ⟨_,H,hH,he⟩ := sm.2.2.2.1 (g p)
    change ContDiffAt ℝ ∞ H (B.chart (g p).1.val,
      chartAt (TotalModel n m) p.2.val p.2.val) at hH
    rw [base p hp] at hH
    refine ⟨H,hH,?_⟩
    filter_upwards [T.open_source.eventually_mem hp,cg.tendsto.eventually he]
      with q hq heq
    change chartAt (TotalModel n m) (e (g p)).val (e (g q)).val =
      H (B.chart (g q).1.val,chartAt (TotalModel n m) p.2.val q.2.val) at heq
    rw [base q hq] at heq
    rw [eval p hp,eval q hq]
    exact heq
  · intro x hx
    have op : IsOpen (f ⁻¹' B.chart.source) :=
      B.chart.open_source.preimage (bundleProjectionContinuous P)
    have hx' : x ∈ f ⁻¹' B.chart.source := by rw [← tt]; exact hx
    obtain ⟨v,hv⟩ := openRetraction op ⟨x,hx'⟩
    have back (y : X) (hy : y ∈ f ⁻¹' B.chart.source) :
        T.symm y = (B.chart (e.symm (v y)).1.val,(e.symm (v y)).2) := by
      have ey := (hv y hy).1
      have h₁ := sm.1 (e.symm (v y))
      rw [e.apply_symm_apply,ey] at h₁
      have h₂ := ret (v y)
      rw [ey,h₁] at h₂
      exact h₂
    obtain ⟨⟨L,hL,eL⟩,_,K,hK,eK⟩ := sm.2.2.2.2 (v x)
    have ex := (hv x hx').1
    change ContDiffAt ℝ ∞ L (chartAt (TotalModel n m) (v x).val (v x).val) at hL
    change ContDiffAt ℝ ∞ K (chartAt (TotalModel n m) (v x).val (v x).val) at hK
    rw [ex] at hL hK
    refine ⟨fun w => (L w,K w),hL.prodMk hK,?_⟩
    have cv := (hv x hx').2
    filter_upwards [op.eventually_mem hx',cv.tendsto.eventually eL,
      cv.tendsto.eventually eK] with y hy h₁ h₂
    change B.chart (e.symm (v y)).1.val =
      L (chartAt (TotalModel n m) (v x).val (v y).val) at h₁
    change chartAt (TotalModel n m) (e.symm (v x)).2.val (e.symm (v y)).2.val =
      K (chartAt (TotalModel n m) (v x).val (v y).val) at h₂
    rw [ex,(hv y hy).1] at h₁ h₂
    rw [back x hx',back y hy]
    exact Prod.ext h₁ h₂

/-- Compact fibers and the two intrinsic lifting conditions give smooth
product charts with a common reference fiber. The actual forward and
inverse fiber maps satisfy the intrinsic holomorphicity criterion. -/
theorem radialAmbientProducts (P : ComplexBundle n m Y f) [ConnectedSpace S]
    (compact : ∀ s : S, IsCompact (f ⁻¹' {s}))
    (r : OneZeroConnection P) (neg : Lifting r (-j0 n)) (pos : Lifting r (j0 n))
    (b : S) (B : LocalRadial.CoordinateBall n S) :
    ∃ T : OpenPartialHomeomorph (Coord n × FiberAt f b) X,
      T.source = B.chart.target ×ˢ (univ : Set (FiberAt f b)) ∧
      T.target = f ⁻¹' B.chart.source ∧
      (∀ p ∈ T.source, f (T p) = B.chart.symm p.1) ∧
      AmbientSmooth m T ∧
      ∀ s : B.chart.source, ∃ F : FiberAt f b ≃ FiberAt f s.val,
        FiberHolomorphic P F.toFun ∧ FiberHolomorphic P F.invFun ∧
        (∀ y, T (B.chart s.val,y) = (F y).val) ∧
        ∀ x : FiberAt f s.val, (T.symm x.val).2 = F.symm x := by
  obtain ⟨hc,_,_,_⟩ := smoothRadialTransportCharts P compact r.toReal r
    (fun _ _ _ _ => rfl) neg pos b
  obtain ⟨η⟩ := Radial.routeExists (n := n) b B.center
  have sm := LocalRadial.chartSmooth r hc B η
  have slices := LocalRadial.sliceBiholomorphic r hc ⟨neg,pos⟩ B η
  let e := LocalRadial.chartEquiv r hc B η
  have op : IsOpen (f ⁻¹' B.chart.source) :=
    B.chart.open_source.preimage (bundleProjectionContinuous P)
  obtain ⟨T,ts,tt,out,ret,base⟩ := productChartOfEquiv B.chart f P.onto
    B.center B.center_mem op e sm.1 sm.2.1 sm.2.2.1
  refine ⟨T,ts,tt,base,ambientSmoothOfRadialEquiv P B e sm T ts tt out ret,?_⟩
  intro s
  obtain ⟨F,hF,hhol,hinv⟩ := slices s
  have eq (y : FiberAt f b) : T (B.chart s.val,y) = (F y).val := by
    rw [out s y]
    exact congrArg (fun g : FiberAt f b → FiberAt f s.val => (g y).val) hF.symm
  refine ⟨F,hhol,hinv,eq,?_⟩
  intro x
  have hp : (B.chart s.val,F.symm x) ∈ T.source := by
    rw [ts]
    exact ⟨B.chart.map_source s.property,mem_univ _⟩
  have he := T.left_inv hp
  rw [eq,F.apply_symm_apply] at he
  exact congrArg Prod.snd he

end ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent.ProductCharts

end

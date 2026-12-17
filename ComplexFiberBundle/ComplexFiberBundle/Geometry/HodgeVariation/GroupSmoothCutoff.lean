import Mathlib
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilyOrbitDerivative
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexRegularity

noncomputable section

open Set Filter Metric
open scoped ContDiff Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes

variable {S κ : Type*} [TopologicalSpace S]

/-- Smoothness of a real function in the given smooth surface atlas. -/
def SmoothRealAt (D : Charts S (Fin 2 → ℝ) κ) (f : S → ℝ) (x : S) : Prop :=
  ContinuousAt f x ∧
    ∀ i, x ∈ (D.c i).source → ContDiffAt ℝ ∞ (f ∘ (D.c i).symm) (D.c i x)

theorem SmoothRealAt.congr {D : Charts S (Fin 2 → ℝ) κ} {f g : S → ℝ} {x : S}
    (hf : SmoothRealAt D f x) (he : g =ᶠ[𝓝 x] f) : SmoothRealAt D g x := by
  refine ⟨hf.1.congr he.symm,fun i hi => (hf.2 i hi).congr_of_eventuallyEq ?_⟩
  have h : Tendsto (D.c i).symm (𝓝 (D.c i x)) (𝓝 x) := by
    have h' := ((D.c i).symm.continuousAt ((D.c i).map_source hi)).tendsto
    rwa [(D.c i).left_inv hi] at h'
  exact h.eventually he

variable [T2Space S]

/-- Pull a smooth bump back through one chart and extend by zero. Its
closed support remains inside the chart because the supporting closed
ball is compact and contained in the target. -/
private theorem chart_cutoff (D : Charts S (Fin 2 → ℝ) κ) {W : Set S} (hw : IsOpen W)
    {x : S} (hx : x ∈ W) :
    ∃ f : S → ℝ, (∀ y, SmoothRealAt D f y) ∧ (∀ y, f y ∈ Icc (0:ℝ) 1) ∧
      (∀ᶠ y in 𝓝 x, f y = 1) ∧ tsupport f ⊆ W := by
  classical
  obtain ⟨i,hi⟩ := D.cover x
  let e := D.c i
  have ht : e x ∈ e.target := e.map_source hi
  have hv : e.symm (e x) ∈ W := by rwa [e.left_inv hi]
  have ho : e.target ∩ e.symm ⁻¹' W ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds ht) ((e.symm.continuousAt ht).preimage_mem_nhds
      (hw.mem_nhds hv))
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ho
  let B : ContDiffBump (e x) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let L := e.symm '' closedBall (e x) r
  have hc : IsClosed L := ((isCompact_closedBall (e x) r).image_of_continuousOn
    (e.symm.continuousOn.mono fun _ h => (hr' h).1)).isClosed
  have hl : L ⊆ e.source ∩ W := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨e.map_target (hr' hz).1,(hr' hz).2⟩
  let f := fun y => if y ∈ e.source then B (e y) else (0 : ℝ)
  have hf : Function.support f ⊆ L := by
    intro y hy
    change f y ≠ 0 at hy
    by_cases h : y ∈ e.source
    · have h' : e y ∈ Function.support B := by
        change B (e y) ≠ 0
        simpa only [f,ite_eq_left h] using hy
      rw [B.support_eq] at h'
      exact ⟨e y,ball_subset_closedBall h',e.left_inv h⟩
    · exact (hy (ite_eq_right h)).elim
  refine ⟨f,?_,?_,?_,(closure_minimal hf hc).trans (fun _ h => (hl h).2)⟩
  · intro y
    by_cases h : y ∈ e.source
    · have hs : SmoothRealAt D (fun z => B (e z)) y := by
        refine ⟨B.continuous.continuousAt.comp (e.continuousAt h),?_⟩
        intro j hj
        have hj' : (D.c j).symm (D.c j y) ∈ e.source := by rwa [(D.c j).left_inv hj]
        exact B.contDiff.contDiffAt.comp _ (D.change j i _ ((D.c j).map_source hj) hj')
      apply hs.congr
      filter_upwards [e.open_source.mem_nhds h] with z hz
      exact ite_eq_left hz
    · have hn : y ∉ L := fun hy => h (hl hy).1
      have hs : SmoothRealAt D (fun _ => 0) y :=
        ⟨continuousAt_const,fun _ _ => contDiffAt_const⟩
      apply hs.congr
      filter_upwards [hc.isOpen_compl.mem_nhds hn] with z hz
      exact not_ne_iff.mp fun hp => hz (hf hp)
  · intro y
    by_cases h : y ∈ e.source
    · rw [show f y = B (e y) from ite_eq_left h]
      exact ⟨B.nonneg,B.le_one⟩
    · rw [show f y = 0 from ite_eq_right h]
      exact ⟨le_rfl,zero_le_one⟩
  · filter_upwards [e.open_source.mem_nhds hi,
      (e.continuousAt hi).eventually B.eventuallyEq_one] with y hy hy'
    exact (show f y = B (e y) from ite_eq_left hy).trans hy'

/-- A smooth cutoff that is one on a neighborhood of the whole compact
set and has closed support inside the prescribed open set. -/
theorem smooth_cutoff (D : Charts S (Fin 2 → ℝ) κ) {K W : Set S}
    (hk : IsCompact K) (hw : IsOpen W) (h : K ⊆ W) :
    ∃ f : S → ℝ, (∀ x, SmoothRealAt D f x) ∧ (∀ x, f x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, f y = 1) ∧ tsupport f ⊆ W := by
  refine hk.induction_on (p := fun A => ∃ f : S → ℝ, (∀ x, SmoothRealAt D f x) ∧
    (∀ x, f x ∈ Icc (0:ℝ) 1) ∧ (∀ x ∈ A, ∀ᶠ y in 𝓝 x, f y = 1) ∧ tsupport f ⊆ W)
    ?_ ?_ ?_ ?_
  · exact ⟨fun _ => 0,fun _ => ⟨continuousAt_const,fun _ _ => contDiffAt_const⟩,
      fun _ => ⟨le_rfl,zero_le_one⟩,fun _ h => h.elim,by simp⟩
  · rintro A C hAC ⟨f,hf,hf',hC,hs⟩
    exact ⟨f,hf,hf',fun x hx => hC x (hAC hx),hs⟩
  · rintro A C ⟨f,hf,hf',hA,hs⟩ ⟨g,hg,hg',hC,ht⟩
    let u := fun a b : ℝ => a+b-a*b
    refine ⟨fun x => u (f x) (g x),?_,?_,?_,?_⟩
    · intro x
      refine ⟨((hf x).1.add (hg x).1).sub ((hf x).1.mul (hg x).1),?_⟩
      intro i hi
      have F := (hf x).2 i hi
      have G := (hg x).2 i hi
      exact (F.add G).sub (F.mul G)
    · intro x
      obtain ⟨fa,fb⟩ := hf' x
      obtain ⟨ga,gb⟩ := hg' x
      change 0 ≤ f x + g x - f x * g x ∧ f x + g x - f x * g x ≤ 1
      exact ⟨by nlinarith [mul_nonneg fa (sub_nonneg.mpr gb)],
        by nlinarith [mul_nonneg (sub_nonneg.mpr fb) (sub_nonneg.mpr gb)]⟩
    · intro x hx
      rcases hx with hx | hx
      · filter_upwards [hA x hx] with y hy
        simp [u,hy]
      · filter_upwards [hC x hx] with y hy
        simp [u,hy]
    · exact (tsupport_binop_subset u (by simp [u]) f g).trans (union_subset hs ht)
  · intro x hx
    obtain ⟨f,hf,hb,h1,hs⟩ := chart_cutoff D hw (h hx)
    exact ⟨{y | ∀ᶠ z in 𝓝 y, f z = 1},
      mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.mpr h1),
      f,hf,hb,fun _ hy => hy,hs⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end

noncomputable section
open Set Filter Metric
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open scoped ContDiff Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes

variable {S G Z κ η : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- A map from the surface to the group is smooth in the chosen
surface and group charts around the point in question. -/
def SmoothGroupAt (D : Charts S (Fin 2 → ℝ) κ) (H : Charts G Z η) (f : S → G)
    (x : S) : Prop :=
  ContinuousAt f x ∧ ∀ i j, x ∈ (D.c i).source → f x ∈ (H.c j).source →
    ContDiffAt ℝ ∞ ((H.c j) ∘ f ∘ (D.c i).symm) (D.c i x)

variable {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
  {f g : S → G} {x : S}

private theorem tendsto_inverse {i : κ} (hi : x ∈ (D.c i).source) :
    Tendsto (D.c i).symm (𝓝 (D.c i x)) (𝓝 x) := by
  have h := ((D.c i).symm.continuousAt ((D.c i).map_source hi)).tendsto
  rwa [(D.c i).left_inv hi] at h

omit [Group G] in
theorem SmoothGroupAt.congr (hf : SmoothGroupAt D H f x) (he : g =ᶠ[𝓝 x] f) :
    SmoothGroupAt D H g x := by
  refine ⟨hf.1.congr he.symm,?_⟩
  intro i j hi hj
  rw [he.self_of_nhds] at hj
  exact (hf.2 i j hi hj).congr_of_eventuallyEq
    (((tendsto_inverse hi).eventually he).mono fun _ ha => congrArg (H.c j) ha)

theorem SmoothGroupAt.one (D : Charts S (Fin 2 → ℝ) κ) (H : Charts G Z η) (x : S) :
    SmoothGroupAt D H (fun _ => 1) x :=
  ⟨continuousAt_const,fun i j _ _ => by
    change ContDiffAt ℝ ∞ (fun _ : Fin 2 → ℝ => H.c j 1) (D.c i x)
    exact contDiffAt_const⟩

variable [FiniteDimensional ℂ Z]

section GroupOperations

variable [IsTopologicalGroup G]

theorem SmoothGroupAt.mul (hg : ComplexSemisimple H e) (hf : SmoothGroupAt D H f x)
    (hg' : SmoothGroupAt D H g x) : SmoothGroupAt D H (fun y => f y * g y) x := by
  let : CompleteSpace Z := FiniteDimensional.completeSpace ℂ Z
  refine ⟨hf.1.mul hg'.1,?_⟩
  intro i k hi hk
  obtain ⟨j,hj⟩ := H.cover (f x)
  obtain ⟨l,hl⟩ := H.cover (g x)
  let F := (H.c j) ∘ f ∘ (D.c i).symm
  let G' := (H.c l) ∘ g ∘ (D.c i).symm
  let u := fun p : Z × Z => (H.c j).symm p.1 * (H.c l).symm p.2
  let a := (H.c j (f x),H.c l (g x))
  have hj' := (H.c j).map_source hj
  have hl' := (H.c l).map_source hl
  have he : u a ∈ (H.c k).source := by
    simpa only [u,a,(H.c j).left_inv hj,(H.c l).left_inv hl] using hk
  have hu : ContinuousAt u a :=
    (((H.c j).symm.continuousAt hj').comp (f := Prod.fst) (x := a) continuousAt_fst).mul
      (((H.c l).symm.continuousAt hl').comp (f := Prod.snd) (x := a) continuousAt_snd)
  have hm : ContDiffAt ℝ ∞ ((H.c k) ∘ u) a := by
    apply contDiffAt_of_eventually_differentiableAt
    filter_upwards [continuousAt_fst.eventually ((H.c j).open_target.eventually_mem hj'),
      continuousAt_snd.eventually ((H.c l).open_target.eventually_mem hl'),
      hu.eventually ((H.c k).open_source.eventually_mem he)] with y h₁ h₂ h₃
    exact hg.mult j l k y.1 y.2 h₁ h₂ h₃
  have hval : (F (D.c i x),G' (D.c i x)) = a := by
    simp only [F,G',a,Function.comp_apply,(D.c i).left_inv hi]
  rw [← hval] at hm
  apply (hm.comp (f := fun y => (F y,G' y)) (D.c i x)
    ((hf.2 i j hi hj).prodMk (hg'.2 i l hi hl))).congr_of_eventuallyEq
  filter_upwards [(tendsto_inverse hi).eventually (hf.1.eventually
    ((H.c j).open_source.eventually_mem hj)),(tendsto_inverse hi).eventually
    (hg'.1.eventually ((H.c l).open_source.eventually_mem hl))] with y h₁ h₂
  simp only [Function.comp_apply,F,G',u,(H.c j).left_inv h₁,(H.c l).left_inv h₂]

theorem SmoothGroupAt.inv (hg : ComplexSemisimple H e) (hf : SmoothGroupAt D H f x) :
    SmoothGroupAt D H (fun y => (f y)⁻¹) x := by
  let : CompleteSpace Z := FiniteDimensional.completeSpace ℂ Z
  refine ⟨hf.1.inv,?_⟩
  intro i k hi hk
  obtain ⟨j,hj⟩ := H.cover (f x)
  have hj' := (H.c j).map_source hj
  let u := fun p : Z => ((H.c j).symm p)⁻¹
  have he : u (H.c j (f x)) ∈ (H.c k).source := by
    simpa only [u,(H.c j).left_inv hj] using hk
  have hu : ContinuousAt u (H.c j (f x)) := ((H.c j).symm.continuousAt hj').inv
  have hm : ContDiffAt ℝ ∞ ((H.c k) ∘ u) (H.c j (f x)) := by
    apply contDiffAt_of_eventually_differentiableAt
    filter_upwards [(H.c j).open_target.eventually_mem hj',
      hu.eventually ((H.c k).open_source.eventually_mem he)] with y h₁ h₂
    exact hg.inv j k y h₁ h₂
  have hval : ((H.c j) ∘ f ∘ (D.c i).symm) (D.c i x) = H.c j (f x) := by
    simp only [Function.comp_apply,(D.c i).left_inv hi]
  rw [← hval] at hm
  apply (hm.comp _ (hf.2 i j hi hj)).congr_of_eventuallyEq
  filter_upwards [(tendsto_inverse hi).eventually (hf.1.eventually
    ((H.c j).open_source.eventually_mem hj))] with y hy
  simp only [Function.comp_apply,u,(H.c j).left_inv hy]

end GroupOperations

/-- Linear interpolation from the identity inside a group chart.
The asserted properties only use points whose segments stay in the chart. -/
def interpolate (H : Charts G Z η) (e : η) (g : G) (t : ℝ) : G :=
  (H.c e).symm ((H.c e) 1 + t • ((H.c e) g - (H.c e) 1))

omit [FiniteDimensional ℂ Z] in
theorem interpolate_properties (D : Charts S (Fin 2 → ℝ) κ)
    (hg : ComplexSemisimple H e) :
    ∃ V : Set G, IsOpen V ∧ (1:G) ∈ V ∧
      (∀ g ∈ V, interpolate H e g 0 = 1 ∧ interpolate H e g 1 = g) ∧
      (∀ t, interpolate H e 1 t = 1) ∧
      (∀ g ∈ V, ∀ t ∈ Icc (0:ℝ) 1,
        ContinuousAt (fun p : G × ℝ => interpolate H e p.1 p.2) (g,t)) ∧
      ∀ (f : S → G) (w : S → ℝ) (x : S), SmoothGroupAt D H f x →
        SmoothRealAt D w x → f x ∈ V → w x ∈ Icc 0 1 →
        SmoothGroupAt D H (fun y => interpolate H e (f y) (w y)) x := by
  let C := H.c e
  have h₁ : (1:G) ∈ C.source := hg.identityChart
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (C.open_target.mem_nhds (C.map_source h₁))
  let V := C.source ∩ C ⁻¹' ball (C 1) r
  have ho : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact inter_mem (C.open_source.mem_nhds hy.1)
      ((C.continuousAt hy.1).preimage_mem_nhds (isOpen_ball.mem_nhds hy.2))
  have ht (g : G) (h : g ∈ V) (t : ℝ) (h' : t ∈ Icc 0 1) :
      C 1 + t • (C g - C 1) ∈ C.target :=
    hr' ((convex_ball (C 1) r).add_smul_sub_mem (mem_ball_self hr) h.2 h')
  have hc (g : G) (h : g ∈ V) (t : ℝ) (h' : t ∈ Icc 0 1) :
      ContinuousAt (fun p : G × ℝ => interpolate H e p.1 p.2) (g,t) := by
    let L := fun p : G × ℝ => C 1 + p.2 • (C p.1 - C 1)
    have hL : ContinuousAt L (g,t) := by
      have hC : ContinuousAt (fun p : G × ℝ => C p.1) (g,t) :=
        (C.continuousAt h.1).comp (f := Prod.fst) continuousAt_fst
      exact continuousAt_const.add (continuousAt_snd.smul (hC.sub continuousAt_const))
    have ht' : L (g,t) ∈ C.target := ht g h t h'
    change ContinuousAt (C.symm ∘ L) (g,t)
    exact (C.symm.continuousAt ht').comp hL
  refine ⟨V,ho,⟨h₁,mem_ball_self hr⟩,?_,?_,hc,?_⟩
  · intro g h
    change C.symm (C 1 + (0:ℝ) • (C g - C 1)) = 1 ∧
      C.symm (C 1 + (1:ℝ) • (C g - C 1)) = g
    have hl : C 1 + (C g - C 1) = C g := by abel
    rw [zero_smul,one_smul,add_zero,hl,C.left_inv h₁,C.left_inv h.1]
    exact ⟨rfl,rfl⟩
  · intro t
    change C.symm (C 1 + t • (C 1 - C 1)) = 1
    rw [sub_self,smul_zero,add_zero,C.left_inv h₁]
  · intro f w x hf hw hx htx
    refine ⟨(hc _ hx _ htx).comp (f := fun y => (f y,w y)) (hf.1.prodMk_nhds hw.1),?_⟩
    intro i j hi hj
    let L := fun y : Fin 2 → ℝ =>
      C 1 + w ((D.c i).symm y) • (C (f ((D.c i).symm y)) - C 1)
    have hL : ContDiffAt ℝ ∞ L (D.c i x) :=
      contDiffAt_const.add ((hw.2 i hi).smul ((hf.2 i e hi hx.1).sub contDiffAt_const))
    have he : L (D.c i x) = C 1 + w x • (C (f x) - C 1) := by
      simp only [L,(D.c i).left_inv hi]
    have hp : L (D.c i x) ∈ C.target := he.symm ▸ ht _ hx _ htx
    have hq : C.symm (L (D.c i x)) ∈ (H.c j).source := by
      rw [he]
      exact hj
    exact (H.change e j _ hp hq).comp (D.c i x) hL

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end

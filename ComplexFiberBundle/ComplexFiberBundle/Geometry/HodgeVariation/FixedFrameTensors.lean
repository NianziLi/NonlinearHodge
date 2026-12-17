import ComplexFiberBundle.Geometry.HodgeVariation.MarkedHiggsStability
import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalFrameSquare

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P E S G ι κ η Z F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [TopologicalSpace S] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The principal action in real source and target charts on the
bundle and a complex coordinate chart on the group. -/
def actionMap (A : Atlas P E S G ι) (H : Charts G Z η) (i j : ι) (k : η) (x : E × Z) :=
  A.c j (A.R ((H.c k).symm x.2) ((A.c i).symm x.1))

variable [Group G] {A : Atlas P E S G ι} {D : Charts S (Fin 2 → ℝ) κ}
    {H : Charts G Z η} {e : η} {v : FixedTensor ι E Z}

/-- The differential of the actual principal action intertwines the given
complex structures on the bundle charts and multiplication by i on the
group coordinate. Both arguments of the action vary. -/
theorem actionMap_deriv (pr : Principal A D H) (hp : fixedPair A H e F v)
    {p : P} {i j : ι} {k : η} {g : G}
    (hi : p ∈ (A.c i).source) (hk : g ∈ (H.c k).source)
    (hj : A.R g p ∈ (A.c j).source) :
    let f := actionMap A H i j k
    let x := (A.c i p,H.c k g)
    DifferentiableAt ℝ f x ∧ ∀ (u : E) (w : Z),
      fderiv ℝ f x (v.J i (A.c i p) u, Complex.I • w) =
        v.J j (A.c j (A.R g p)) (fderiv ℝ f x (u,w)) := by
  let f := actionMap A H i j k
  let x := (A.c i p,H.c k g)
  obtain ⟨C,C',_,_,ha⟩ := hp.2.1 0 (mem_univ _) i j k p g hi hk hj
  let s := fun y : E × Z => ((0 : Fin 0 → ℂ),y.1)
  let a := fun y : E × Z => (C.chart (s y),y.2)
  let b := fun y : E × Z => ((0 : Fin 0 → ℂ),f y)
  let t := fun q : ((Fin 0 → ℂ) × F) × Z =>
    let y := C.chart.symm q.1
    C'.chart (y.1,f (y.2,q.2))
  have ht : DifferentiableAt ℂ t (a x) := ha
  have hbval : b x = (0,A.c j (A.R g p)) := by
    simp only [b,f,x,actionMap,(H.c k).left_inv hk,(A.c i).left_inv hi]
  have hsrc : s x ∈ C.chart.source := C.mem
  have htgt : b x ∈ C'.chart.source := by rw [hbval]; exact C'.mem
  -- Continuity of the original action ensures the inverse adapted
  -- coordinate chart is available on a full neighborhood.
  have hbc : ContinuousAt b x := by
    let u := fun y : E × Z => ((H.c k).symm y.2,(A.c i).symm y.1)
    have hu : ContinuousAt u x :=
      (((H.c k).symm.continuousAt ((H.c k).map_source hk)).comp
        (x := x) (f := Prod.snd) continuousAt_snd).prodMk
        (((A.c i).symm.continuousAt ((A.c i).map_source hi)).comp
          (x := x) (f := Prod.fst) continuousAt_fst)
    have hv : ContinuousAt (fun y => A.R (u y).1 (u y).2) x :=
      pr.joint.continuousAt.comp (f := u) hu
    have hj' : A.R (u x).1 (u x).2 ∈ (A.c j).source := by
      simpa only [u,x,(H.c k).left_inv hk,(A.c i).left_inv hi] using hj
    have hfc : ContinuousAt f x := ((A.c j).continuousAt hj').comp
      (f := fun y => A.R (u y).1 (u y).2) hv
    exact continuousAt_const.prodMk hfc
  -- In the two adapted charts the defining identity is C' ∘ b = t ∘ a.
  have h₀ := hasFDerivAt_const (𝕜 := ℝ) (0 : Fin 0 → ℂ) x
  have hs := h₀.prodMk hasFDerivAt_fst
  have hc := (C.smooth.contDiffAt (C.chart.open_source.mem_nhds hsrc)).differentiableAt
    (by simp)
  have da := (hc.hasFDerivAt.comp (f := s) x hs).prodMk hasFDerivAt_snd
  have he : C'.chart ∘ b =ᶠ[𝓝 x] t ∘ a := by
    filter_upwards [(show ContinuousAt s x from hs.continuousAt).eventually
      (C.chart.open_source.eventually_mem hsrc)] with y hy
    change C'.chart (0,f y) =
      C'.chart ((C.chart.symm (C.chart (s y))).1,f ((C.chart.symm (C.chart (s y))).2,y.2))
    exact congrArg (fun z : (Fin 0 → ℂ) × E => C'.chart (z.1,f (z.2,y.2)))
      (C.chart.left_inv hy).symm
  have dt := (ht.hasFDerivAt.restrictScalars ℝ).comp (f := a) x da
  have dh := dt.congr_of_eventuallyEq he
  have hci := (C'.inverseSmooth.contDiffAt
    (C'.chart.open_target.mem_nhds (C'.chart.map_source htgt))).differentiableAt (by simp)
  have db : DifferentiableAt ℝ b x := by
    apply (hci.comp (f := C'.chart ∘ b) x dh.differentiableAt).congr_of_eventuallyEq
    filter_upwards [hbc.eventually (C'.chart.open_source.eventually_mem htgt)] with y hy
    exact (C'.chart.left_inv hy).symm
  have hf : DifferentiableAt ℝ f x := db.snd
  -- Recover the derivative of the real action by differentiating the
  -- same identity, then use injectivity of the target chart derivative.
  have hc' := (C'.smooth.contDiffAt (C'.chart.open_source.mem_nhds htgt)).differentiableAt
    (by simp)
  have de := (hc'.hasFDerivAt.comp (f := b) x (h₀.prodMk hf.hasFDerivAt)).unique dh
  have chain (u : E) (w : Z) :
      fderiv ℝ C'.chart (b x) (0,fderiv ℝ f x (u,w)) =
        fderiv ℂ t (a x) (fderiv ℝ C.chart (s x) (0,u),w) :=
    DFunLike.congr_fun de (u,w)
  rw [hbval] at chain
  have hJ (u : E) : fderiv ℝ C.chart (s x) (0,v.J i (A.c i p) u) =
      Complex.I • fderiv ℝ C.chart (s x) (0,u) := by
    simpa only [total,s,x,smul_zero,map_zero,zero_add] using
      C.complexStructure _ C.mem (0,u)
  have hJ' (u : E) :
      fderiv ℝ C'.chart (0,A.c j (A.R g p)) (0,v.J j (A.c j (A.R g p)) u) =
        Complex.I • fderiv ℝ C'.chart (0,A.c j (A.R g p)) (0,u) := by
    simpa only [total,smul_zero,map_zero,zero_add] using C'.complexStructure _ C'.mem (0,u)
  refine ⟨hf,?_⟩
  intro u w
  have eq : ((0 : Fin 0 → ℂ),fderiv ℝ f x (v.J i (A.c i p) u,Complex.I • w)) =
      (0,v.J j (A.c j (A.R g p)) (fderiv ℝ f x (u,w))) := by
    apply C'.injective
    rw [chain,hJ',chain,hJ]
    exact (fderiv ℂ t (a x)).map_smul Complex.I (fderiv ℝ C.chart (s x) (0,u),w)
  exact congrArg Prod.snd eq

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart

variable {P E S G ι κ η Z F : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι} {H : Charts G Z η} {e : η} {v : FixedTensor ι E Z}
    {D : Charts S (Fin 2 → ℝ) κ}

set_option maxHeartbeats 2400000

/-- A local principal frame, in real coordinates on the total space,
with the group argument expressed in its complex chart. -/
def frameMap (A : Atlas P E S G ι) (H : Charts G Z η) (j : ι) (k : η)
    (σ : ℂ → P) (x : ℂ × Z) := A.c j (A.R ((H.c k).symm x.2) (σ x.1))

/-- In a fixed right translate of a frame the form is given by the
inverse adjoint rule. Move from chart j to the translated frame chart
using the tensor overlap law of the fixed pair. -/
private theorem translated_form (hp : fixedPair A H e F v)
    {c : OpenPartialHomeomorph S ℂ} {σ : ℂ → P} {z : ℂ} {a : Z}
    (hs : Marked.FrameGerm A c v σ z a) {g : G} {j : ι}
    (hj : A.R g (σ z) ∈ (A.c j).source)
    (hd : DifferentiableAt ℝ (A.c j ∘ A.R g ∘ σ) z) (u : ℂ) :
    v.Φ j (A.c j (A.R g (σ z))) (fderiv ℝ (A.c j ∘ A.R g ∘ σ) z u) =
      u • adjointAt H e g⁻¹ a := by
  obtain ⟨i,hi⟩ := A.cover (σ z)
  let l := A.tr i g
  let ρ := A.R g ∘ σ
  let y := A.c j (ρ z)
  obtain ⟨hl,he⟩ := Marked.translated_point hi g
  have hyt : y ∈ (A.c j).target := (A.c j).map_source hj
  have hy : (A.c j).symm y = ρ z := (A.c j).left_inv hj
  have hyl : (A.c j).symm y ∈ (A.c l).source := by rw [hy]; exact hl
  have dc := (A.change j l y hyt hyl).differentiableAt (by simp)
  have hρ : ContinuousAt ρ z := (A.cR g).continuousAt.comp hs.1.2.2.1
  have hq : (A.c l ∘ (A.c j).symm) ∘ (A.c j ∘ ρ) =ᶠ[𝓝 z] A.c i ∘ σ := by
    filter_upwards [hs.1.2.2.1.eventually ((A.c i).open_source.eventually_mem hi),
      hρ.eventually ((A.c j).open_source.eventually_mem hj)] with t ht ht'
    change A.c l ((A.c j).symm (A.c j (ρ t))) = A.c i (σ t)
    rw [(A.c j).left_inv ht']
    exact (Marked.translated_point ht g).2
  have hv : fderiv ℝ (A.c l ∘ (A.c j).symm) y
      (fderiv ℝ (A.c j ∘ ρ) z u) = fderiv ℝ (A.c i ∘ σ) z u := by
    have eq := hq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z dc hd] at eq
    exact DFunLike.congr_fun eq u
  have hv' : A.c l ((A.c j).symm y) = A.c i (σ z) := by rw [hy]; exact he
  have ht : v.Φ j y (fderiv ℝ (A.c j ∘ ρ) z u) =
      v.Φ l (A.c l ((A.c j).symm y))
        (fderiv ℝ (A.c l ∘ (A.c j).symm) y (fderiv ℝ (A.c j ∘ ρ) z u)) :=
    hp.1.formOverlap 0 (Set.mem_univ _) j l y hyt hyl _
  rw [hv,hv'] at ht
  have hr : v.Φ l (A.c i (σ z)) (fderiv ℝ (A.c i ∘ σ) z u) =
      adjointAt H e g⁻¹ (v.Φ i (A.c i (σ z)) (fderiv ℝ (A.c i ∘ σ) z u)) :=
    (hp.2.2 0 (Set.mem_univ _) i _ ((A.c i).map_source hi)).2 g _
  have hσ : v.Φ i (A.c i (σ z)) (fderiv ℝ (A.c i ∘ σ) z u) = u • a :=
    ((hs.1.2.2.2 i hi).2 u).2
  rw [hσ,map_smul] at hr
  exact ht.trans hr

/-- The moving group argument introduces only a vertical tangent.
The principal form kills it, leaving the value in the fixed translate. -/
theorem frameMap_form (pr : Principal A D H) (hg : ComplexSemisimple H e)
    (hp : fixedPair A H e F v) {c : OpenPartialHomeomorph S ℂ} {σ : ℂ → P}
    {z : ℂ} {a : Z} (hs : Marked.FrameGerm A c v σ z a) {g : G} {j : ι} {k : η}
    (hk : g ∈ (H.c k).source) (hj : A.R g (σ z) ∈ (A.c j).source)
    (hf : DifferentiableAt ℝ (frameMap A H j k σ) (z,H.c k g)) (w : ℂ × Z) :
    v.Φ j (A.c j (A.R g (σ z))) (fderiv ℝ (frameMap A H j k σ) (z,H.c k g) w) =
      w.1 • adjointAt H e g⁻¹ a := by
  let x := (z,H.c k g)
  let p := A.R g (σ z)
  let τ := fun q : ℂ × Z => A.R ((H.c k).symm q.2) (σ q.1)
  let ρ := A.R g ∘ σ
  let f := frameMap A H j k σ
  let r := A.c j ∘ ρ
  have ht : τ x = p := by simp only [τ,x,p,(H.c k).left_inv hk]
  have hfx : f x = A.c j p := congrArg (A.c j) ht
  have dr : DifferentiableAt ℝ r z := by
    have hd := hf.comp (f := fun t : ℂ => (t,H.c k g)) z
      (differentiableAt_id.prodMk (differentiableAt_const _))
    simpa only [Function.comp_def,frameMap,(H.c k).left_inv hk,r,ρ] using hd
  have ct : ContinuousAt τ x :=
    pr.joint.continuousAt.comp (f := fun q : ℂ × Z => ((H.c k).symm q.2,σ q.1))
      ((((H.c k).symm.continuousAt ((H.c k).map_source hk)).comp (x := x) (f := Prod.snd)
        continuousAt_snd).prodMk_nhds (hs.1.2.2.1.comp (x := x) (f := Prod.fst) continuousAt_fst))
  have cr : ContinuousAt (ρ ∘ Prod.fst) x :=
    ((A.cR g).continuousAt.comp hs.1.2.2.1).comp (x := x) (f := Prod.fst) continuousAt_fst
  obtain ⟨l,hl⟩ := D.cover (A.π p)
  let b := D.c l ∘ A.π ∘ (A.c j).symm
  have db : DifferentiableAt ℝ b (A.c j p) :=
    (pr.projection j l _ ((A.c j).map_source hj)
      (by rw [(A.c j).left_inv hj]; exact hl)).differentiableAt (by simp)
  have hq : b ∘ f =ᶠ[𝓝 x] b ∘ (r ∘ Prod.fst) := by
    have hm : τ x ∈ (A.c j).source := by rw [ht]; exact hj
    filter_upwards [ct.eventually ((A.c j).open_source.eventually_mem hm),
      cr.eventually ((A.c j).open_source.eventually_mem hj)] with q h₁ h₂
    change D.c l (A.π ((A.c j).symm (A.c j (τ q)))) =
      D.c l (A.π ((A.c j).symm (A.c j (ρ q.1))))
    change ρ q.1 ∈ (A.c j).source at h₂
    rw [(A.c j).left_inv h₁,(A.c j).left_inv h₂]
    exact congrArg (D.c l) (((A.fibers (σ q.1) (τ q)).2 ⟨_,rfl⟩).symm.trans
      ((A.fibers (σ q.1) (ρ q.1)).2 ⟨g,rfl⟩))
  have hv : fderiv ℝ b (A.c j p) (fderiv ℝ f x w - fderiv ℝ r z w.1) = 0 := by
    have db' : DifferentiableAt ℝ b (f x) := by rw [hfx]; exact db
    have ds : DifferentiableAt ℝ (r ∘ Prod.fst) x :=
      dr.comp (f := Prod.fst) x differentiableAt_fst
    have dh := hq.fderiv_eq (𝕜 := ℝ)
    have df : DifferentiableAt ℝ f x := hf
    rw [fderiv_comp x db' df,fderiv_comp x db ds,
      fderiv_comp x dr (differentiableAt_fst (p := x)),hfx,fderiv_fst] at dh
    rw [map_sub,sub_eq_zero]
    exact DFunLike.congr_fun dh w
  obtain ⟨u,hu⟩ := (vertical_iff_infinitesimal pr hg hj hl _).mp hv
  have hz : v.Φ j (A.c j p) (infinitesimal A H e j p u) = 0 := by
    have h := (hp.2.2 0 (Set.mem_univ _) j _ ((A.c j).map_source hj)).1 u
    rw [(A.c j).left_inv hj] at h
    exact h
  rw [← hu,map_sub] at hz
  exact (sub_eq_zero.mp hz).trans (translated_form hp hs hj dr w.1)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {P S G E Z F κ η ι : Type*} [TopologicalSpace S]
    [TopologicalSpace P] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {A : Atlas P E S G ι} {v : FixedTensor ι E Z}

/-- The inverse frame chart is complex linear to first order for the
original complex structure on the actual bundle. Its vertical form is
the original form, expressed by the same adjoint coefficient. -/
theorem frameMap_tensors (pr : Principal A D H) (hg : ComplexSemisimple H e)
    (hp : fixedPair A H e F v) {c : OpenPartialHomeomorph S ℂ} {σ : ℂ → P}
    {z : ℂ} {a : Z} (hs : Marked.FrameGerm A c v σ z a)
    {g : G} {j : ι} {k : η}
    (hk : g ∈ (H.c k).source) (hj : A.R g (σ z) ∈ (A.c j).source) :
    let f := frameMap A H j k σ
    let q := (z,H.c k g)
    DifferentiableAt ℝ f q ∧ ∀ w,
      fderiv ℝ f q (Complex.I • w) = v.J j (A.c j (A.R g (σ z))) (fderiv ℝ f q w) ∧
      v.Φ j (A.c j (A.R g (σ z))) (fderiv ℝ f q w) = w.1 • adjointAt H e g⁻¹ a := by
  intro f q
  obtain ⟨i,hi⟩ := A.cover (σ z)
  obtain ⟨hσ,he⟩ := hs.1.2.2.2 i hi
  obtain ⟨ha,hJ⟩ := actionMap_deriv pr hp hi hk hj
  let d := fun x : ℂ × Z => (A.c i (σ x.1),x.2)
  let L := (fderiv ℝ ((A.c i) ∘ σ) z).comp (ContinuousLinearMap.fst ℝ ℂ Z)
  have hd : HasFDerivAt d (L.prod (ContinuousLinearMap.snd ℝ ℂ Z)) q :=
    (hσ.hasFDerivAt.comp (f := Prod.fst) q
      (ContinuousLinearMap.fst ℝ ℂ Z).hasFDerivAt).prodMk
      (ContinuousLinearMap.snd ℝ ℂ Z).hasFDerivAt
  have hsame : f =ᶠ[𝓝 q] (actionMap A H i j k ∘ d) := by
    have hs' : ContinuousAt (fun y : ℂ × Z => σ y.1) q :=
      hs.1.2.2.1.comp (f := Prod.fst) (x := q) continuousAt_fst
    filter_upwards [hs'.eventually ((A.c i).open_source.eventually_mem hi)] with y hy
    simp only [f,actionMap,frameMap,d,Function.comp_apply,(A.c i).left_inv hy]
  have hc := (ha.hasFDerivAt.comp (f := d) q hd).congr_of_eventuallyEq hsame
  refine ⟨hc.differentiableAt,fun w => ⟨?_,frameMap_form pr hg hp hs hk hj hc.differentiableAt w⟩⟩
  rw [hc.fderiv]
  have hi' : L (Complex.I • w) = v.J i (A.c i (σ z)) (L w) := (he w.1).1
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    hi']
  exact hJ (L w) w.2

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end

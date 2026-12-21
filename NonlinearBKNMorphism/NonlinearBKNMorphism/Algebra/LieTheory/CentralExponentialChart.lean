import NonlinearBKNMorphism.Algebra.LieTheory.OneParameterExtension

/-! Li–Sheng, Associated bundles, Definition 2.34. The adjoint criterion
uses connectedness and generation by one-parameter subgroups. Two inverse
function arguments give a smooth ambient extension of the logarithm on
the center. -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieGroups.RealCenter.Frame

variable {E V K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] (C : Frame K E)

lemma mulDifferential : HasFDerivAt C.mulC
    ((ContinuousLinearMap.fst ℝ E E) + ContinuousLinearMap.snd ℝ E E) (0,0) := by
  have hd := (C.smooth_mul.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  change HasFDerivAt C.mulC (fderiv ℝ C.mulC (0,0)) (0,0) at hd
  have hz : HasDerivAt (fun _ : ℝ => (0 : E)) 0 0 := hasDerivAt_const ..
  have h1 (v : E) : fderiv ℝ C.mulC (0,0) (v,0) = v := by
    apply (along hd ((ray v).prodMk hz) (by simp)).unique
    apply (ray v).congr_of_eventuallyEq
    filter_upwards [(rayLimit v).eventually C.read_pt] with t ht
    simp only [mulC,C.pt_zero,mul_one,ht]
  have h2 (v : E) : fderiv ℝ C.mulC (0,0) (0,v) = v := by
    apply (along hd (hz.prodMk (ray v)) (by simp)).unique
    apply (ray v).congr_of_eventuallyEq
    filter_upwards [(rayLimit v).eventually C.read_pt] with t ht
    simp only [mulC,C.pt_zero,one_mul,ht]
  have he : fderiv ℝ C.mulC (0,0) =
      (ContinuousLinearMap.fst ℝ E E) + ContinuousLinearMap.snd ℝ E E := by
    apply ContinuousLinearMap.ext
    rintro ⟨x,y⟩
    change fderiv ℝ C.mulC (0,0) (x,y) = x+y
    calc
      _ = fderiv ℝ C.mulC (0,0) ((x,0)+(0,y)) := by simp
      _ = _ := by rw [map_add,h1,h2]
  rwa [he] at hd

structure Param (f : V → K) (D : V →L[ℝ] E) : Prop where
  zero : f 0 = 1
  tend : Tendsto f (𝓝 0) (𝓝 1)
  deriv : HasFDerivAt (fun x => C.read (f x)) D 0
  smooth : ContDiffAt ℝ ∞ (fun x => C.read (f x)) 0

lemma paramMul {f g : V → K} {A B : V →L[ℝ] E} (hf : C.Param f A) (hg : C.Param g B) :
    C.Param (fun x => f x * g x) (A+B) := by
  have e : (fun x => C.read (f x * g x)) =ᶠ[𝓝 0]
      (fun x => C.mulC (C.read (f x),C.read (g x))) := by
    filter_upwards [hf.tend.eventually C.pt_read,hg.tend.eventually C.pt_read] with x hx hy
    simp only [mulC,hx,hy]
  have h0 : (C.read (f 0),C.read (g 0)) = ((0,0) : E × E) := by
    rw [hf.zero,hg.zero,C.read_one]
  have hd := chain C.mulDifferential (hf.deriv.prodMk hg.deriv) h0
  have hs : ContDiffAt ℝ ∞ C.mulC (0,0) := C.smooth_mul.self_of_nhds
  have hc := smoothChain hs (hf.smooth.prodMk hg.smooth) h0
  refine ⟨by rw [hf.zero,hg.zero,one_mul],by simpa only [one_mul] using hf.tend.mul hg.tend,
    ?_,hc.congr_of_eventuallyEq e⟩
  exact hd.congr_of_eventuallyEq e

lemma paramLine {v : E} {f : ℝ → K} (hf : C.Line v f)
    (hs : ContDiffAt ℝ ∞ (fun t => C.read (f t)) 0) (a : V →L[ℝ] ℝ) :
    C.Param (fun x => f (a x)) (a.smulRight v) := by
  have ht : Tendsto a (𝓝 0) (𝓝 0) := by simpa only [map_zero] using a.continuous.tendsto 0
  have hd : HasFDerivAt (fun t => C.read (f t))
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v) (a 0) := by
    rw [map_zero]; exact hf.deriv.hasFDerivAt
  have hs' : ContDiffAt ℝ ∞ (fun t => C.read (f t)) (a 0) := by rw [map_zero]; exact hs
  exact ⟨by rw [map_zero,hf.zero],hf.tend.comp ht,hd.comp 0 a.hasFDerivAt,
    hs'.comp 0 a.contDiff.contDiffAt⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- Products of the one-parameter groups of a basis have the prescribed
first differential. P records properties preserved by taking products. -/
lemma axes (j : V →L[ℝ] E) (P : (V → K) → Prop) (h1 : P (fun _ => 1))
    (hm : ∀ f g, P f → P g → P (fun x => f x * g x))
    (hl : ∀ v (a : V →L[ℝ] ℝ) (f : ℝ → K), C.Line (j v) f → P (fun x => f (a x))) :
    ∃ f : V → K, P f ∧ C.Param f j := by
  classical
  let b := Module.finBasis ℝ V
  let a (i : Fin (Module.finrank ℝ V)) := (b.coord i).toContinuousLinearMap
  let D (i : Fin (Module.finrank ℝ V)) := (a i).smulRight (j (b i))
  have he : (∑ i, D i) = j := by
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.sum_apply]
    change (∑ i, b.repr x i • j (b i)) = j x
    simpa only [map_sum,map_smul] using congrArg j (b.sum_repr x)
  have go (s : Finset (Fin (Module.finrank ℝ V))) :
      ∃ f : V → K, P f ∧ C.Param f (∑ i ∈ s, D i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      refine ⟨fun _ => 1,h1,rfl,tendsto_const_nhds,?_,contDiffAt_const⟩
      exact hasFDerivAt_const ..
    | @insert i s hi ih =>
      obtain ⟨f,hf,df⟩ := ih
      obtain ⟨g,hg,sg⟩ := C.lineExists (j (b i))
      rw [Finset.sum_insert hi]
      exact ⟨_,hm _ _ (hl (b i) (a i) g hg) hf,C.paramMul (C.paramLine hg sg (a i)) df⟩
  simpa only [he] using go Finset.univ

lemma lineAd {v : E} {f : ℝ → K} (hv : v ∈ C.center) (hf : C.Line v f) :
    ∀ᶠ t in 𝓝 (0 : ℝ), C.Ad (f t) = ContinuousLinearMap.id ℝ E := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let d (s : ℝ) := C.Ad (f s)
  have h0 : HasDerivAt d 0 0 := by
    have h := C.ad_curve hf.zero hf.tend hf.deriv
    change C.ad v = 0 at hv
    rw [hv] at h
    exact h
  have ha := hf.tend.eventually C.action_near
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt d 0 t := by
    filter_upwards [ha] with t ht
    let A := ContinuousLinearMap.compL ℝ E E E (d t)
    have h1 := shiftDeriv h0 ((hasDerivAt_id' t).sub_const t) (sub_self t)
    have h2 := along A.hasFDerivAt h1 rfl
    rw [map_zero] at h2
    apply h2.congr_of_eventuallyEq
    have ts : Tendsto (fun s : ℝ => s-t) (𝓝 t) (𝓝 0) := by
      have h : Continuous (fun s : ℝ => s-t) := continuous_id.sub continuous_const
      simpa only [sub_self] using h.tendsto t
    filter_upwards [ts.eventually ha] with s hs
    change C.Ad (f s) = (C.Ad (f t)).comp (C.Ad (f (s-t)))
    rw [← C.Ad_mul ht hs,← hf.add,add_comm t,sub_add_cancel]
  filter_upwards [constantNear hd] with t ht
  exact ht.trans (by unfold d; rw [hf.zero,C.Ad_center (Subgroup.one_mem _)])

variable [ConnectedSpace K]

lemma centralOfDifferential (g : K)
    (hg : HasFDerivAt (C.action g) (ContinuousLinearMap.id ℝ E) 0) :
    g ∈ Subgroup.center K := by
  let H : K → K := fun x => g*x*g⁻¹
  have one : H 1 = 1 := by simp [H]
  have mul (x y : K) : H (x*y) = H x*H y := by unfold H; group
  have comm (v : E) (f : ℝ → K) (hf : C.Line v f) : ∀ t, H (f t) = f t := by
    have hh : C.Line v (fun t => H (f t)) := by
      refine ⟨by rw [hf.zero,one],fun x y => by rw [hf.add,mul],?_,?_⟩
      · have hc : Continuous H := (continuous_const.mul continuous_id).mul continuous_const
        simpa only [Function.comp_def,one] using (hc.tendsto 1).comp hf.tend
      · have d := along hg hf.deriv (by rw [hf.zero,C.read_one])
        apply d.congr_of_eventuallyEq
        filter_upwards [hf.tend.eventually C.pt_read] with t ht
        simp only [H,action,ht]
    exact congrFun (C.lineUnique hh hf)
  obtain ⟨a,ha,da⟩ := C.axes (ContinuousLinearMap.id ℝ E)
    (fun f => ∀ x, H (f x) = f x) (fun _ => one)
    (fun f k hf hk x => by rw [mul,hf,hk])
    (fun v l f hf x => comm v f hf (l x))
  obtain ⟨u,u0,su,_,hu⟩ := inverseAtZero (f := fun x => C.read (a x))
    (show C.read (a 0) = 0 by rw [da.zero,C.read_one]) da.smooth da.deriv
  have tu : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [u0] using su.continuousAt.tendsto
  have tn := da.tend.comp (tu.comp C.read_lim)
  have nearFix : ∀ᶠ x in 𝓝 (1 : K), H x = x := by
    filter_upwards [C.pt_read,tn.eventually C.pt_read,C.read_lim.eventually hu] with x hx hy hz
    have e : a (u (C.read x)) = x := hy.symm.trans ((congrArg C.pt hz).trans hx)
    exact e ▸ ha (u (C.read x))
  let s := {x : K | H x = x}
  have loc (x : K) : ∀ᶠ y in 𝓝 x, y ∈ s ↔ x ∈ s := by
    have t : Tendsto (fun y : K => x⁻¹*y) (𝓝 x) (𝓝 1) := by
      have h : Continuous (fun y : K => x⁻¹*y) := continuous_const.mul continuous_id
      simpa only [inv_mul_cancel] using h.tendsto x
    filter_upwards [t.eventually nearFix] with y hy
    have e : H x * (x⁻¹*y) = H y := by rw [← hy,← mul,mul_inv_cancel_left]
    change H y = y ↔ H x = x
    constructor
    · intro h
      exact mul_right_cancel (show H x * (x⁻¹*y) = x * (x⁻¹*y) by
        rw [e,h,mul_inv_cancel_left])
    · intro h; rw [← e,h,mul_inv_cancel_left]
  have ho : IsOpen s := isOpen_iff_mem_nhds.mpr fun x hx =>
    (loc x).mono fun _ hy => hy.mpr hx
  have hc : IsClosed s := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx =>
    (loc x).mono fun _ hy h => hx (hy.mp h))
  have hcl : IsClopen s := by constructor <;> assumption
  have hu' := hcl.eq_univ ⟨1,one⟩
  apply Subgroup.mem_center_iff.mpr
  intro x
  have h : H x = x := show x ∈ s by rw [hu']; exact mem_univ _
  exact (mul_inv_eq_iff_eq_mul.mp (show g*x*g⁻¹ = x from h)).symm

lemma centralLine {v : E} {f : ℝ → K} (hv : v ∈ C.center) (hf : C.Line v f) :
    ∀ t, f t ∈ Subgroup.center K := by
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ Subgroup.center K := by
    filter_upwards [C.lineAd hv hf,hf.tend.eventually C.action_near] with t ht hd
    rw [ht] at hd
    exact C.centralOfDifferential _ hd
  apply extendProperty _ h
  intro x y hx hy
  rw [hf.add]
  exact Subgroup.mul_mem _ hx hy

def zExp (v : C.center) := C.exponential v.val

def inclusion : C.center →L[ℝ] E := C.center.subtype.toContinuousLinearMap

lemma centralParam : C.Param C.zExp C.inclusion ∧
    (∀ x y, C.zExp (x+y) = C.zExp x*C.zExp y) ∧
    ∀ x, C.zExp x ∈ Subgroup.center K := by
  let P (f : C.center → K) := (∀ x y, f (x+y) = f x*f y) ∧
    ∀ x, f x ∈ Subgroup.center K
  have hm (f g : C.center → K) (hf : P f) (hg : P g) : P (fun x => f x*g x) := by
    constructor
    · intro x y
      change f (x+y) * g (x+y) = (f x * g x) * (f y * g y)
      rw [hf.1,hg.1,mul_assoc (f x) (f y),← mul_assoc (f y) (g x),
        Subgroup.mem_center_iff.mp (hg.2 x) (f y)]
      simp only [mul_assoc]
    · exact fun x => Subgroup.mul_mem _ (hf.2 x) (hg.2 x)
  have hl (v : C.center) (a : C.center →L[ℝ] ℝ) (f : ℝ → K)
      (hf : C.Line (C.inclusion v) f) : P (fun x => f (a x)) := by
    refine ⟨?_,fun x => C.centralLine v.property hf (a x)⟩
    intro x y
    change f (a (x+y)) = f (a x) * f (a y)
    rw [map_add,hf.add]
  obtain ⟨f,hf,hj⟩ := C.axes C.inclusion P
    ⟨fun _ _ => (one_mul _).symm,fun _ => Subgroup.one_mem _⟩ hm hl
  have he : f = C.zExp := by
    funext x
    have h : C.Line x.val (fun t : ℝ => f (t • x)) := by
      refine ⟨by rw [zero_smul,hj.zero],?_,hj.tend.comp (rayLimit x),?_⟩
      · intro s t; rw [add_smul,hf.1]
      · exact along hj.deriv (ray x) (zero_smul ℝ x)
    simpa only [one_smul,zExp] using C.exponential_value h
  rw [he] at hf hj
  exact ⟨hj,hf⟩

/-- A local inverse on the connected central directions. The extension
is smooth in the ambient identity coordinates. -/
theorem logarithm : ∃ l : E → C.center, l 0 = 0 ∧ ContDiffAt ℝ ∞ l 0 ∧
    (∀ᶠ v in 𝓝 (0 : C.center), l (C.read (C.zExp v)) = v) ∧
    ∀ᶠ g in 𝓝 (1 : K), g ∈ Subgroup.center K → C.zExp (l (C.read g)) = g := by
  obtain ⟨hj,_,hz⟩ := C.centralParam
  obtain ⟨p,hp⟩ := splitLinear C.inclusion (fun _ _ h => Subtype.ext h)
  let J := p.prod C.ad
  have hi : Function.Injective J := by
    intro x y h
    have hx : p x = p y := congrArg Prod.fst h
    have hy : C.ad x = C.ad y := congrArg Prod.snd h
    have hm : x-y ∈ C.center := by
      change C.ad (x-y) = 0
      rw [map_sub,hy,sub_self]
    let z : C.center := ⟨x-y,hm⟩
    have he : z = 0 := by
      rw [← hp z]
      change p (x-y) = 0
      rw [map_sub,hx,sub_self]
    exact sub_eq_zero.mp (congrArg Subtype.val he)
  obtain ⟨s,hs⟩ := splitLinear J hi
  let B (x : E) := C.Ad (C.pt x)
  let G (x : E) := s (p x,B x-B 0)
  have dB : HasFDerivAt (fun x => B x-B 0) C.ad 0 :=
    (C.ad_smooth.differentiableAt (by simp)).hasFDerivAt.sub_const _
  have dG : HasFDerivAt G (ContinuousLinearMap.id ℝ E) 0 := by
    have hd : HasFDerivAt G (s.comp J) 0 :=
      s.hasFDerivAt.comp 0 (p.hasFDerivAt.prodMk dB)
    have eq : s.comp J = ContinuousLinearMap.id ℝ E := ContinuousLinearMap.ext hs
    rwa [eq] at hd
  have sG : ContDiffAt ℝ ∞ G 0 :=
    s.contDiff.contDiffAt.comp 0 (p.contDiff.contDiffAt.prodMk
      (C.ad_smooth.sub contDiffAt_const))
  have g0 : G 0 = 0 := by simp only [G,map_zero,sub_self]; exact map_zero s
  obtain ⟨u,_,_,hu,_⟩ := inverseAtZero g0 sG dG
  let F (x : C.center) := p (C.read (C.zExp x))
  have dF : HasFDerivAt F (ContinuousLinearMap.id ℝ C.center) 0 := by
    have hd : HasFDerivAt F (p.comp C.inclusion) 0 := p.hasFDerivAt.comp 0 hj.deriv
    have eq : p.comp C.inclusion = ContinuousLinearMap.id ℝ C.center := ContinuousLinearMap.ext hp
    rwa [eq] at hd
  have sF : ContDiffAt ℝ ∞ F 0 := p.contDiff.contDiffAt.comp 0 hj.smooth
  have f0 : F 0 = 0 := by simp only [F,hj.zero,C.read_one,map_zero]
  obtain ⟨l,l0,sl,hl,hr⟩ := inverseAtZero f0 sF dF
  let L (x : E) := l (p x)
  have L0 : L 0 = 0 := by simp only [L,map_zero,l0]
  have sL : ContDiffAt ℝ ∞ L 0 := by
    have h : ContDiffAt ℝ ∞ l (p 0) := by rw [map_zero]; exact sl
    exact h.comp 0 p.contDiff.contDiffAt
  refine ⟨L,L0,sL,hl,?_⟩
  have tL : Tendsto L (𝓝 0) (𝓝 0) := by simpa only [L0] using sL.continuousAt.tendsto
  have tp : Tendsto p (𝓝 0) (𝓝 0) := by simpa only [map_zero] using p.continuous.tendsto 0
  let a (g : K) := C.zExp (L (C.read g))
  have ta : Tendsto a (𝓝 1) (𝓝 1) := hj.tend.comp (tL.comp C.read_lim)
  filter_upwards [C.pt_read,ta.eventually C.pt_read,C.read_lim.eventually hu,
    (C.read_lim.comp ta).eventually hu,(tp.comp C.read_lim).eventually hr]
    with g hg ha h1 h2 he
  intro hcentral
  have hcoord : p (C.read (a g)) = p (C.read g) := he
  have hG : G (C.read (a g)) = G (C.read g) := by
    change s (p (C.read (a g)),C.Ad (C.pt (C.read (a g)))-B 0) =
      s (p (C.read g),C.Ad (C.pt (C.read g))-B 0)
    rw [hcoord,ha,hg,C.Ad_center (show a g ∈ Subgroup.center K from hz _),C.Ad_center hcentral]
  have hread : C.read (a g) = C.read g := h2.symm.trans ((congrArg u hG).trans h1)
  exact ha.symm.trans ((congrArg C.pt hread).trans hg)

end ComplexFiberBundle.Algebra.LieGroups.RealCenter.Frame
end

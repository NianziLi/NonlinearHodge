import NonlinearBKNMorphism.Algebra.LieTheory.ConnectedCenterExponentialLattice
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
Li–Sheng, Associated bundles, Definition 2.34, line 1051.
The local inverse at the identity gives open image and isolated kernel.
The translates of an injectivity neighborhood are the covering sheets.
-/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieGroups.CentralCover
open ComplexFiberBundle.Algebra.LieGroups.RealCenter

lemma finiteOfOpenPoints (X : Type*) [TopologicalSpace X] [CompactSpace X]
    (h : ∀ x : X, IsOpen ({x} : Set X)) : Finite X := by
  classical
  have hu : (univ : Set X) ⊆ ⋃ x : X, ({x} : Set X) := by
    intro x _
    exact mem_iUnion.mpr ⟨x,mem_singleton x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => ({x} : Set X)) h hu
  refine Finite.of_surjective (fun x : ↥s => x.val) ?_
  intro x
  have hx : x ∈ s := by simpa using hs (mem_univ x)
  exact ⟨⟨x,hx⟩,rfl⟩

section Groups
variable {D K : Type*} [Group D] [TopologicalSpace D]
  [Group K] [TopologicalSpace K]

/-- The open neighborhood of a base point is `f '' W`. Its sheets are
`k * W` for `k` in the kernel. The uniqueness clause gives disjointness
and exhaustion. Openness and continuity make each restriction a homeomorphism. -/
structure FiniteCovering (f : D →* K) : Prop where
  continuous : Continuous f
  openMap : IsOpenMap f
  onto : Function.Surjective f
  finite : Finite f.ker
  sheets : ∀ y : K, ∃ W : Set D, IsOpen W ∧ y ∈ f '' W ∧ InjOn f W ∧
    ∀ z : D, f z ∈ f '' W ↔ ∃! k : f.ker, k.val⁻¹ * z ∈ W

variable [IsTopologicalGroup D] [IsTopologicalGroup K]

lemma tendstoInverseMul (x : D) :
    Tendsto (fun y : D => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
  simpa only [inv_mul_cancel] using
    (show Continuous (fun y : D => x⁻¹ * y) from
      continuous_const.mul continuous_id).tendsto x

private lemma tendstoLeft (x : D) :
    Tendsto (fun y : D => x * y) (𝓝 1) (𝓝 x) := by
  simpa only [mul_one] using
    (show Continuous (fun y : D => x * y) from
      continuous_const.mul continuous_id).tendsto (1 : D)

private lemma coverAtIdentity [CompactSpace D] [T2Space K] [ConnectedSpace K]
    (f : D →* K) (h0 : Tendsto f (𝓝 1) (𝓝 1))
    (him : ∀ s ∈ 𝓝 (1 : D), f '' s ∈ 𝓝 (1 : K))
    (hker : ∀ᶠ x in 𝓝 (1 : D), f x = 1 → x = 1) : FiniteCovering f := by
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have h : Tendsto (fun y : D => f x * f (x⁻¹ * y)) (𝓝 x) (𝓝 (f x)) :=
      (tendstoLeft (f x)).comp (h0.comp (tendstoInverseMul x))
    change Tendsto (fun y : D => f y) (𝓝 x) (𝓝 (f x))
    simpa only [map_mul,map_inv,mul_inv_cancel_left] using h
  have ho : IsOpenMap f := by
    intro s hs
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    let t : Set D := {z | x * z ∈ s}
    have ht : t ∈ 𝓝 (1 : D) := (tendstoLeft x) (hs.mem_nhds hx)
    filter_upwards [(tendstoInverseMul (f x)) (him t ht)] with y hy
    obtain ⟨z,hz,he⟩ := hy
    change f z = (f x)⁻¹ * y at he
    exact ⟨x*z,hz,by rw [map_mul,he,mul_inv_cancel_left]⟩
  have hn : range f ∈ 𝓝 (1 : K) := by
    simpa only [image_univ] using him univ univ_mem
  have hl (x : K) : ∀ᶠ y in 𝓝 x, y ∈ range f ↔ x ∈ range f := by
    filter_upwards [(tendstoInverseMul x) hn] with y hy
    obtain ⟨a,ha⟩ := hy
    change f a = x⁻¹ * y at ha
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨b*a⁻¹,by rw [map_mul,hb,map_inv,ha,mul_inv_rev,inv_inv,
        mul_inv_cancel_left]⟩
    · rintro ⟨b,hb⟩
      exact ⟨b*a,by rw [map_mul,hb,ha,mul_inv_cancel_left]⟩
  have hcl : IsClopen (range f) := by
    refine ⟨isOpen_compl_iff.mp ?_,?_⟩
    · exact isOpen_iff_mem_nhds.mpr fun x hx =>
        (hl x).mono fun _ hy => mt hy.mp hx
    · exact isOpen_iff_mem_nhds.mpr fun x hx =>
        (hl x).mono fun _ hy => hy.mpr hx
  have hon : Function.Surjective f := by
    have hu := hcl.eq_univ ⟨f 1,1,rfl⟩
    intro y
    change y ∈ range f
    rw [hu]
    exact mem_univ _
  refine ⟨hc,ho,hon,?_,?_⟩
  · have hk : IsClosed (f.ker : Set D) :=
      isClosed_eq hc (show Continuous (fun _ : D => (1 : K)) from continuous_const)
    letI : CompactSpace f.ker := isCompact_iff_compactSpace.mp hk.isCompact
    apply finiteOfOpenPoints
    intro a
    apply isOpen_iff_mem_nhds.mpr
    intro b hb
    change b = a at hb
    subst b
    have ht : Tendsto (fun x : f.ker => a.val⁻¹ * x.val) (𝓝 a) (𝓝 1) :=
      (tendstoInverseMul a.val).comp (continuous_subtype_val.tendsto a)
    filter_upwards [ht.eventually hker] with x hx
    have he : a.val⁻¹ * x.val = 1 := hx (by
      rw [map_mul,map_inv,show f a.val = 1 from a.property,
        show f x.val = 1 from x.property,inv_one,one_mul])
    exact Subtype.ext (inv_mul_eq_one.mp he).symm
  · have ht : Tendsto (fun p : D × D => p.1⁻¹ * p.2)
        (𝓝 (1,1)) (𝓝 1) := by
      simpa only [inv_mul_cancel] using
        (show Continuous (fun p : D × D => p.1⁻¹ * p.2) from
          continuous_fst.inv.mul continuous_snd).tendsto (1,1)
    have hd : ∀ᶠ p : D × D in 𝓝 (1,1), f p.1 = f p.2 → p.1 = p.2 := by
      filter_upwards [ht.eventually hker] with p hp
      intro he
      exact inv_mul_eq_one.mp (hp (by rw [map_mul,map_inv,he,inv_mul_cancel]))
    obtain ⟨s,hs,t,ht',hst⟩ := mem_nhds_prod_iff.mp hd
    obtain ⟨U,hU,hop,h1⟩ := mem_nhds_iff.mp (inter_mem hs ht')
    have hin : InjOn f U := by
      intro x hx y hy
      exact hst (show (x,y) ∈ s ×ˢ t from ⟨(hU hx).1,(hU hy).2⟩)
    intro y
    obtain ⟨a,rfl⟩ := hon y
    let W : Set D := {x | a⁻¹ * x ∈ U}
    have hw : IsOpen W := hop.preimage
      (show Continuous (fun x : D => a⁻¹ * x) from continuous_const.mul continuous_id)
    have ha : a ∈ W := by
      change a⁻¹ * a ∈ U
      rwa [inv_mul_cancel]
    have hi : InjOn f W := by
      intro x hx z hz e
      have he := hin (show a⁻¹*x ∈ U from hx) (show a⁻¹*z ∈ U from hz)
        (by rw [map_mul,map_mul,e])
      exact mul_left_cancel he
    refine ⟨W,hw,⟨a,ha,rfl⟩,hi,?_⟩
    intro z
    have he (k : f.ker) : f (k.val⁻¹ * z) = f z := by
      rw [map_mul,map_inv,show f k.val = 1 from k.property,inv_one,one_mul]
    constructor
    · rintro ⟨v,hv,hfv⟩
      let k : f.ker := ⟨z*v⁻¹,by
        change f (z*v⁻¹) = 1
        rw [map_mul,map_inv,hfv,mul_inv_cancel]⟩
      have hk : k.val⁻¹ * z ∈ W := by
        change (z*v⁻¹)⁻¹ * z ∈ W
        rwa [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
      refine ⟨k,hk,?_⟩
      intro j hj
      have eq := hi hj hk ((he j).trans (he k).symm)
      exact Subtype.ext (inv_injective (mul_right_cancel eq))
    · rintro ⟨k,hk,_⟩
      exact ⟨_,hk,he k⟩

/-- A regular parametrization with invertible differential gives a finite
cover. A continuous local right inverse to the source parametrization
suffices, so the torus can be handled in angular coordinates. -/
theorem coverFromParam [CompactSpace D] [T2Space K] [ConnectedSpace K]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (f : D →* K) (C : Frame K E)
    (p : F → D) (q : D → F) (hp0 : p 0 = 1)
    (hp : Tendsto p (𝓝 0) (𝓝 1)) (hq : Tendsto q (𝓝 1) (𝓝 0))
    (hr : ∀ᶠ x in 𝓝 (1 : D), p (q x) = x)
    (A : F ≃L[ℝ] E) (h : C.Param (fun x => f (p x)) (A : F →L[ℝ] E)) :
    FiniteCovering f := by
  letI : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let g : F → E := fun x => C.read (f (p x))
  have d : HasFDerivAt g (A : F →L[ℝ] E) 0 := h.deriv
  have s : ContDiffAt ℝ ∞ g 0 := h.smooth
  have hd : HasStrictFDerivAt g (A : F →L[ℝ] E) 0 := by
    first
    | exact s.hasStrictFDerivAt' d (by simp)
    | rw [← d.fderiv]
      exact s.hasStrictFDerivAt (by simp)
  let e := hd.toOpenPartialHomeomorph g
  have es : (0 : F) ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  have e0 : e 0 = 0 := by
    change C.read (f (p 0)) = 0
    rw [hp0,map_one,C.read_one]
  have et : (0 : E) ∈ e.target := by
    have h' := e.map_source es
    rwa [e0] at h'
  have ei : e.symm 0 = 0 := by
    have h' := e.left_inv es
    rwa [e0] at h'
  have invlim : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    simpa only [ei] using (e.symm.continuousAt et).tendsto
  have rd : Tendsto C.read (𝓝 1) (𝓝 0) := C.read_lim
  have li : Tendsto (fun y => e.symm (C.read y)) (𝓝 1) (𝓝 0) := invlim.comp rd
  refine coverAtIdentity f ?_ ?_ ?_
  · exact (h.tend.comp hq).congr' (hr.mono fun _ hx => congrArg f hx)
  · intro U hU
    filter_upwards [li (hp hU),rd (e.open_target.mem_nhds et),
      li.eventually (h.tend.eventually C.pt_read),C.pt_read] with y hy hey hpy hry
    refine ⟨p (e.symm (C.read y)),hy,?_⟩
    have he : C.read (f (p (e.symm (C.read y)))) = C.read y := e.right_inv hey
    exact hpy.symm.trans ((congrArg C.pt he).trans hry)
  · filter_upwards [hq (e.open_source.mem_nhds es),hr] with x hx hqx
    intro hfx
    have he : e (q x) = e 0 := by
      change C.read (f (p (q x))) = C.read (f (p 0))
      rw [hqx,hfx,hp0,map_one]
    exact hqx.symm.trans ((congrArg p (e.injOn hx es he)).trans hp0)

/-- Conjugation along a connected group is constant on the finite kernel. -/
theorem kernelCommutes [T2Space D] {P : Type*} [Group P]
    [TopologicalSpace P] [ConnectedSpace P] (f : D →* K)
    (h : FiniteCovering f) (i : P →* D) (hi : Continuous i)
    (k : f.ker) (x : P) : i x * k.val = k.val * i x := by
  letI : Finite f.ker := h.finite
  let c : P → f.ker := fun y => ⟨i y * k.val * (i y)⁻¹,by
    change f (i y * k.val * (i y)⁻¹) = 1
    rw [map_mul,map_mul,map_inv,show f k.val = 1 from k.property,
      mul_one,mul_inv_cancel]⟩
  have ht : Continuous (fun y => i y * k.val * (i y)⁻¹) :=
    (hi.mul continuous_const).mul hi.inv
  have hc : Continuous c := ht.subtype_mk (fun y => (c y).property)
  have hk : IsClopen ({k} : Set f.ker) :=
    ⟨isClosed_singleton,isClosed_compl_iff.mp (Set.toFinite _).isClosed⟩
  have h1 : (1 : P) ∈ c ⁻¹' {k} := by
    change c 1 = k
    apply Subtype.ext
    change i 1 * k.val * (i 1)⁻¹ = k.val
    rw [map_one,one_mul,inv_one,mul_one]
  have hu := (hk.preimage hc).eq_univ ⟨1,h1⟩
  have he : c x = k := by
    change x ∈ c ⁻¹' {k}
    rw [hu]
    exact mem_univ _
  have he' : i x * k.val * (i x)⁻¹ = k.val := congrArg Subtype.val he
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using
    congrArg (fun y => y * i x) he'

end Groups
end ComplexFiberBundle.Algebra.LieGroups.CentralCover
end

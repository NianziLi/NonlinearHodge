import ComplexFiberBundle.Geometry.HodgeVariation.RawPrincipalForms
import ComplexFiberBundle.Geometry.HodgeVariation.RechartCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.RechartValues

noncomputable section
open Set Filter
open scoped Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {B F E Z : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- Factor the change of holomorphic charts through a chart over the
same real coordinates. Its first differential fixes the base component,
so the two relative form laws compose on vertical vectors. -/
private theorem preserves_after_overlap {C T D : Patch B F E Z} {p : B × E}
    {f : B × E → B × E} {L : Z →L[ℂ] Z}
    (hc : p ∈ C.c.source) (ht : p ∈ T.c.source)
    (h₁ : DifferentiableAt ℂ (C.transition T id) (C.c p))
    (h₂ : DifferentiableAt ℂ (T.transition D f) (T.c p))
    (h₃ : C.Preserves T id p L)
    (h₄ : T.Preserves D f p (ContinuousLinearMap.id ℂ Z)) :
    C.Preserves D f p L := by
  have hn : ∀ᶠ z in 𝓝 (C.c p), C.c.symm z ∈ T.c.source :=
    (C.c.symm.continuousAt (C.c.map_source hc)).eventually
      (T.c.open_source.eventually_mem (by rw [C.c.left_inv hc]; exact ht))
  have hf : Prod.fst ∘ C.transition T id =ᶠ[𝓝 (C.c p)] Prod.fst := by
    filter_upwards [hn,C.c.open_target.eventually_mem (C.c.map_source hc)] with z hz hz'
    change (T.c (C.c.symm z)).1 = z.1
    rw [T.first _ hz,← C.first _ (C.c.map_target hz'),C.c.right_inv hz']
  have hu := (ContinuousLinearMap.fst ℂ B F).hasFDerivAt.comp (C.c p) h₁.hasFDerivAt
  have he := hu.unique ((ContinuousLinearMap.fst ℂ B F).hasFDerivAt.congr_of_eventuallyEq hf)
  have hv (v : F) : (0,(fderiv ℂ (C.transition T id) (C.c p) (0,v)).2) =
      fderiv ℂ (C.transition T id) (C.c p) (0,v) :=
    Prod.ext (DFunLike.congr_fun he (0,v)).symm rfl
  have hp : C.transition T id (C.c p) = T.c p := by
    simp only [Patch.transition,Function.comp_apply,id_eq,C.c.left_inv hc]
  have hq : C.transition D f =ᶠ[𝓝 (C.c p)] T.transition D f ∘ C.transition T id := by
    filter_upwards [hn] with z hz
    simp only [Patch.transition,Function.comp_apply,id_eq,T.c.left_inv hz]
  rw [← hp] at h₂
  have hd := ((h₂.hasFDerivAt.comp (C.c p) h₁.hasFDerivAt).congr_of_eventuallyEq hq).fderiv
  intro v
  rw [hd,ContinuousLinearMap.comp_apply,hp,← hv v]
  exact (h₄ _).trans (h₃ v)

variable {P S G ι : Type*} [TopologicalSpace P] [TopologicalSpace S]
    {A : Atlas P E S G ι} {U : Set B}
    [Group G] [TopologicalSpace G] {η : Type*} {H : Charts G Z η} {e : η}

/-- Right translation followed by a change to any real chart containing
the image transforms the relative form by the inverse adjoint action. -/
theorem PrincipalLaw.real_translation {R : Coordinates A U F Z}
    (hl : PrincipalLaw R H e) {i j : ι} {g : G} {p : B × E} {C D : Patch B F E Z}
    (hi : C ∈ R.charts i) (hj : D ∈ R.charts j) (hc : p ∈ C.c.source)
    (hx : (A.c (A.tr i g)).symm p.2 ∈ (A.c j).source)
    (hd : realChange A (A.tr i g) j p ∈ D.c.source) :
    C.Preserves D (realChange A (A.tr i g) j) p (adjointAt H e g⁻¹) := by
  have hp := R.inside i C hi hc
  have ht : p ∈ U ×ˢ (A.c (A.tr i g)).target := by rw [A.tr_target]; exact hp
  obtain ⟨T,ht',hT⟩ := R.cover (A.tr i g) p ht
  obtain ⟨k,hg⟩ := H.cover g
  have a := (A.c i).map_target hp.2
  have b := (A.c (A.tr i g)).map_target ht.2
  have eq := A.tr_inv i g p.2 hp.2
  have ha := hl.action p.1 hp.1 i (A.tr i g) k ((A.c i).symm p.2) g a hg
    (eq ▸ b) C hi T ht'
  rw [(A.c i).right_inv hp.2,← eq,(A.c (A.tr i g)).right_inv ht.2] at ha
  have hu : DifferentiableAt ℂ (C.transition T id) (C.c p) :=
    holomorphic_translate hp.2 hc hg (ha hc hT)
  obtain ⟨hdiff,hform⟩ := R.overlap (A.tr i g) j T D ht' hj p hT hx hd
  exact preserves_after_overlap hc hT hu hdiff (hl.transforms i g C T hi ht' p hc hT) hform

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw
open BundleTypes

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {B F E E' Z : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {P S G ι κ : Type*} [TopologicalSpace P] [TopologicalSpace S]
    {A : Atlas P E S G ι} {A' : Atlas P E' S G κ} {U : Set B}

variable [Group G] [TopologicalSpace G] {η δ : Type*} {H : Charts G Z η} {e : η}
    {T : Charts S (Fin 2 → ℝ) δ} {R : Coordinates A U F Z}

namespace Rechart

variable {i j : ι} {r s : κ} {C D : Patch B F E Z} {p : P} {b : B}
    (h : SmoothBundleMap A A' id) (h' : SmoothBundleMap A' A id)
    (hr : A'.R = A.R) (hp : Principal A T H)

include hr hp in
theorem moved_action {k : η} {g : G} (hl : PrincipalLaw R H e) (hb : b ∈ U)
    (hu : p ∈ (A'.c r).source) (hg : g ∈ (H.c k).source)
    (hv : A'.R g p ∈ (A'.c s).source)
    (hC : C ∈ R.charts i) (hD : D ∈ R.charts j)
    (hc : (b,A'.c r p) ∈ (moved h h' i r C).c.source)
    (hd : (b,A'.c s (A'.R g p)) ∈ (moved h h' j s D).c.source) :
    JointAction A' H (moved h h' i r C) (moved h h' j s D) r s k (b,A'.c r p) g := by
  rw [hr] at hd hv
  obtain ⟨hi,hi'⟩ := (moved_mem h h' hu).mp hc
  obtain ⟨hj,hj'⟩ := (moved_mem h h' hv).mp hd
  have ha := hl.action b hb i j k p g hi hg hj C hC D hD hi' hj'
  let z := (C.c (b,A.c i p),H.c k g)
  let f := fun q : (B × F) × Z => A.R ((H.c k).symm q.2) (point A i C q.1)
  have hf : ContinuousAt f z := hp.joint.continuousAt.comp
    (f := fun q : (B × F) × Z => ((H.c k).symm q.2,point A i C q.1))
    ((((H.c k).symm.continuousAt ((H.c k).map_source hg)).comp (x := z) (f := Prod.snd)
      continuousAt_snd).prodMk_nhds
      ((point_cont hi hi').comp (x := z) (f := Prod.fst) continuousAt_fst))
  have he : f z ∈ (A'.c s).source := by
    simpa only [f,z,(H.c k).left_inv hg,point_at hi hi'] using hv
  unfold JointAction
  rw [moved_at h h' C i b hu]
  apply ha.congr_of_eventuallyEq
  filter_upwards [hf.eventually ((A'.c s).open_source.eventually_mem he),
    continuousAt_fst.eventually (point_near hi hi' hu)] with q hq hq'
  change (moved h h' j s D).c ((C.c.symm q.1).1,A'.c s
    (A'.R ((H.c k).symm q.2) (point A' r (moved h h' i r C) q.1))) =
    D.c ((C.c.symm q.1).1,A.c j (f q))
  rw [hr,point_moved h h' hq']
  exact moved_at h h' D j _ hq

include hr hp in
theorem moved_horizontal (hl : PrincipalLaw R H e) (hg : ComplexSemisimple H e)
    (hb : b ∈ U) (hu : p ∈ (A'.c r).source) (hC : C ∈ R.charts i)
    (hc : (b,A'.c r p) ∈ (moved h h' i r C).c.source) (w : Z) :
    (moved h h' i r C).a ((moved h h' i r C).c (b,A'.c r p))
      (fderiv ℝ (orbit A' H e r (moved h h' i r C) b p) (H.c e 1) w) = 0 := by
  obtain ⟨hi,hi'⟩ := (moved_mem h h' hu).mp hc
  have hf : ContinuousAt (fun z => A.R ((H.c e).symm z) p) (H.c e 1) :=
    hp.joint.continuousAt.comp (f := fun z => ((H.c e).symm z,p))
      (((H.c e).symm.continuousAt ((H.c e).map_source hg.identityChart)).prodMk_nhds
        continuousAt_const)
  have he : A.R ((H.c e).symm (H.c e 1)) p ∈ (A'.c r).source := by
    rwa [(H.c e).left_inv hg.identityChart,hp.unit]
  have heq : orbit A' H e r (moved h h' i r C) b p =ᶠ[𝓝 (H.c e 1)] orbit A H e i C b p := by
    filter_upwards [hf.eventually ((A'.c r).open_source.eventually_mem he)] with z hz
    rw [orbit,orbit,hr,moved_at h h' C i b hz]
  rw [moved_at h h' C i b hu,heq.fderiv_eq]
  exact hl.annihilates b hb i p hi C hC hi' w

end Rechart

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw
open BundleTypes

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {B F E E' Z : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {P S G ι κ : Type*} [TopologicalSpace P] [TopologicalSpace S]
    {A : Atlas P E S G ι} {A' : Atlas P E' S G κ} {U : Set B}

variable [Group G] [TopologicalSpace G] {η δ : Type*} {H : Charts G Z η} {e : η}
    {T : Charts S (Fin 2 → ℝ) δ} {R : Coordinates A U F Z}

namespace Rechart

variable {i j : ι} {r : κ} {g : G} {C D : Patch B F E Z}
    (h : SmoothBundleMap A A' id) (h' : SmoothBundleMap A' A id)
    (hr : A'.R = A.R)

include hr in
omit [Group G] [TopologicalSpace G] in
private theorem translated_inverse {x : E} (g : G) (hi : x ∈ (A.c i).target)
    (hu : (A.c i).symm x ∈ (A'.c r).source) :
    (A'.c (A'.tr r g)).symm (A'.c r ((A.c i).symm x)) = (A.c (A.tr i g)).symm x := by
  rw [A'.tr_inv r g _ ((A'.c r).map_source hu),hr,(A'.c r).left_inv hu,A.tr_inv i g x hi]

include hr in
theorem moved_translation (hl : PrincipalLaw R H e)
    (hC : C ∈ R.charts i) (hD : D ∈ R.charts j) {p : P} {b : B}
    (hu : p ∈ (A'.c r).source) (hc : (b,A'.c r p) ∈ (moved h h' i r C).c.source)
    (hd : (b,A'.c r p) ∈ (moved h h' j (A'.tr r g) D).c.source) :
    (moved h h' i r C).Preserves (moved h h' j (A'.tr r g) D) id (b,A'.c r p)
      (adjointAt H e g⁻¹) := by
  obtain ⟨hi,hi'⟩ := (moved_mem h h' hu).mp hc
  have ht : (A'.c (A'.tr r g)).symm (A'.c r p) = (A.c (A.tr i g)).symm (A.c i p) := by
    rw [A'.tr_inv r g _ ((A'.c r).map_source hu),hr,(A'.c r).left_inv hu,
      A.tr_inv i g _ ((A.c i).map_source hi),(A.c i).left_inv hi]
  have hj : (A'.c (A'.tr r g)).symm (A'.c r p) ∈ (A.c j).source := hd.1.2.2
  have hj' : (b,A.c j ((A'.c (A'.tr r g)).symm (A'.c r p))) ∈ D.c.source := hd.2
  rw [ht] at hj hj'
  have hv := hl.real_translation (g := g) hC hD hi' hj hj'
  refine transfer (C' := moved h h' i r C) (D' := moved h h' j (A'.tr r g) D)
    (f' := id) (p' := (b,A'.c r p)) hv rfl rfl (moved_at h h' C i b hu) ?_ ?_
  · change D.c (b,A.c j ((A'.c (A'.tr r g)).symm (A'.c r p))) =
      D.c (b,A.c j ((A.c (A.tr i g)).symm (A.c i p)))
    rw [ht]
  · filter_upwards [point_near hi hi' hu,
      C.c.open_target.eventually_mem (C.c.map_source hi')] with z hz hz'
    have hx := (R.inside _ _ hC (C.c.map_target hz')).2
    have he := translated_inverse hr g hx hz
    exact congrArg (fun y => D.c ((C.c.symm z).1,A.c j y)) he

end Rechart

/-- The pullback atlas carries the same holomorphic principal action,
horizontal relative form and inverse adjoint transformation law. -/
theorem PrincipalLaw.rechart (hl : PrincipalLaw R H e) (A' : Atlas P E' S G κ)
    (h : SmoothBundleMap A A' id) (h' : SmoothBundleMap A' A id)
    (hr : A'.R = A.R) (hp : Principal A T H) (hg : ComplexSemisimple H e) :
    PrincipalLaw (R.rechart A' h h') H e := by
  constructor
  · rintro b hb r s k p g hu hk hv _ ⟨i,C,hC,rfl⟩ _ ⟨j,D,hD,rfl⟩ hc hd
    exact Rechart.moved_action h h' hr hp hl hb hu hk hv hC hD hc hd
  · rintro b hb r p hu _ ⟨i,C,hC,rfl⟩ hc w
    exact Rechart.moved_horizontal h h' hr hp hl hg hb hu hC hc w
  · rintro r g _ _ ⟨i,C,hC,rfl⟩ ⟨j,D,hD,rfl⟩ ⟨b,x⟩ hc hd
    have hx : x ∈ (A'.c r).target := hc.1.2.1
    have hm := Rechart.moved_translation h h' hr hl hC hD (g := g) (b := b)
      ((A'.c r).map_target hx)
    rw [(A'.c r).right_inv hx] at hm
    exact hm hc hd

/-- Rebuild the family in a new real atlas on the same total space,
including all the principal laws and the overlap formulas for its tensors. -/
theorem Coordinates.rechart_principal (R : Coordinates A U F Z) (hl : PrincipalLaw R H e)
    (A' : Atlas P E' S G κ)
    (h : SmoothBundleMap A A' id) (h' : SmoothBundleMap A' A id)
    (hr : A'.R = A.R) (hp : Principal A T H) (hg : ComplexSemisimple H e) :
    ∃ R' : Coordinates A' U F Z, PrincipalLaw R' H e ∧
      ∀ b ∈ U, ∀ (p : P) i j, p ∈ (A.c i).source → p ∈ (A'.c j).source →
        let d := fderiv ℝ (A'.c j ∘ (A.c i).symm) (A.c i p)
        (∀ w, d (R.K i (b,A.c i p) w) = R'.K j (b,A'.c j p) w) ∧
        (∀ w, d (R.J i (b,A.c i p) w) = R'.J j (b,A'.c j p) (d w)) ∧
        ∀ w, R.Φ i (b,A.c i p) w = R'.Φ j (b,A'.c j p) (d w) :=
  ⟨R.rechart A' h h',hl.rechart A' h h' hr hp hg,
    fun _ hb _ _ _ hi hj => R.rechart_values A' h h' hb hi hj⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw
end

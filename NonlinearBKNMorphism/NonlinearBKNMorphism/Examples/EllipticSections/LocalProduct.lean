import NonlinearBKNMorphism.Examples.EllipticSections.Suspension

/-!
# Holomorphic local products of the elliptic suspension

The source over each base chart includes the full compact fiber. In
product coordinates the flat leaves have constant second coordinate.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.EllipticSections
open Subexamples.Conic.Elliptic Filter Set Topology Complex
open scoped Manifold ContDiff
variable (L M : PeriodPair) (a : Base M)
local notation "J" => 𝓘(ℂ, ℂ)
local notation "K" => 𝓘(ℂ, ℂ × ℂ)
local notation "P" => (ModelWithCorners.prod J J)

def block (p : ℂ × Base M) := fiber L M a p.1 p.2

theorem continuous_block : Continuous (block L M a) :=
  (trivialization L M a).symm.continuous.comp
    (((covering L).continuous.comp continuous_fst).prodMk
      (continuous_snd.add ((covering M).continuous.comp
        ((correction L M a).continuous.comp continuous_fst))))

theorem block_derivative (p : ℂ × Base M) :
    HasMFDerivAt P K (block L M a) p (ContinuousLinearMap.id ℂ (ℂ × ℂ)) := by
  let u := ((covering M).surjective p.2).choose
  let v := ((spaceCover L M a).surjective (block L M a p)).choose
  let z : ℂ × ℂ := (p.1,atlasChart M u p.2)
  have hp : quotient L M a z ∈ (spaceChart L M a v).source := by
    change quotient L M a (p.1,atlasChart M u p.2) ∈ _
    rw [← fiber_quotient,atlasChart_right M u (mem_chart_source _ _)]
    exact mem_chart_source _ (block L M a p)
  obtain ⟨c,hc⟩ := translated L M a v z hp
  have he : (fun w : ℂ × ℂ ↦ spaceChart L M a v
      (block L M a (w.1,(atlasChart M u).symm w.2))) =ᶠ[𝓝 z] fun w ↦ w + c := by
    simp only [block,atlasChart_symm,fiber_quotient]
    exact hc
  exact ⟨(continuous_block L M a).continuousAt,
    (((hasFDerivAt_id z).add_const c).congr_of_eventuallyEq he).hasFDerivWithinAt⟩

def unroll (s : ℂ) (x : Space L M a) : ℂ × Base M :=
  let t := atlasChart L s (project L M a x)
  (t,(trivialization L M a x).2 - projection M (correction L M a t))

def productChart (s : ℂ) : OpenPartialHomeomorph (Space L M a) (ℂ × Base M) where
  toFun := unroll L M a s
  invFun := block L M a
  source := project L M a ⁻¹' (atlasChart L s).source
  target := Prod.fst ⁻¹' (atlasChart L s).target
  map_source' _ h := (atlasChart L s).map_source h
  map_target' p h := by
    change project L M a (fiber L M a p.1 p.2) ∈ (atlasChart L s).source
    rw [project_fiber,← atlasChart_symm L s]
    exact (atlasChart L s).map_target h
  left_inv' x h := by
    apply (trivialization L M a).injective
    change trivialization L M a (fiber L M a _ _) = _
    simp only [fiber,unroll,Homeomorph.apply_symm_apply,atlasChart_right L s h,sub_add_cancel]
    rfl
  right_inv' p h := by
    have he := (atlasChart L s).right_inv (show p.1 ∈ (atlasChart L s).target from h)
    rw [atlasChart_symm] at he
    change unroll L M a s (fiber L M a p.1 p.2) = _
    simp only [unroll,project_fiber,he]
    simp [fiber]
  open_source := (atlasChart L s).open_source.preimage (trivialization L M a).continuous.fst
  open_target := (atlasChart L s).open_target.preimage continuous_fst
  continuousOn_toFun := by
    have h := (atlasChart L s).continuousOn.comp
      (trivialization L M a).continuous.fst.continuousOn (mapsTo_preimage _ _)
    exact h.prodMk ((trivialization L M a).continuous.snd.continuousOn.sub
      (((covering M).continuous.comp (correction L M a).continuous).comp_continuousOn h))
  continuousOn_invFun := (continuous_block L M a).continuousOn

theorem unroll_lift (s : ℂ) (p : ℂ × ℂ) (h : projection L p.1 ∈ (atlasChart L s).source) :
    ∃ c : ℂ, (fun w ↦ unroll L M a s (quotient L M a w)) =ᶠ[𝓝 p]
      fun w ↦ (w.1+c,projection M (w.2 - correction L M a c)) := by
  obtain ⟨c,hc⟩ := translation L s _ h
  refine ⟨c,?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually hc] with w hw
  change atlasChart L s (projection L w.1) = w.1 + c at hw
  simp only [unroll,project_quotient,trivialization_quotient,hw]
  change (w.1+c,projection M (w.2 + correction L M a w.1) -
      projection M (correction L M a (w.1+c))) = _
  rw [map_add,map_add,map_add,map_sub]
  congr 1
  abel

theorem productChart_derivative (s : ℂ) (x : Space L M a)
    (hx : x ∈ (productChart L M a s).source) :
    HasMFDerivAt K P (productChart L M a s) x (ContinuousLinearMap.id ℂ (ℂ × ℂ)) := by
  let u := ((spaceCover L M a).surjective x).choose
  let v := ((covering M).surjective (unroll L M a s x).2).choose
  let p := spaceChart L M a u x
  have hp : quotient L M a p = x := spaceChart_right L M a u (mem_chart_source _ x)
  have h : projection L p.1 ∈ (atlasChart L s).source := by
    rw [← project_quotient L M a p,hp]
    exact hx
  obtain ⟨c,hc⟩ := unroll_lift L M a s p h
  have hm : projection M (p.2 - correction L M a c) ∈ (atlasChart M v).source := by
    have he : unroll L M a s x = (p.1+c,projection M (p.2 - correction L M a c)) := by
      exact (congrArg (unroll L M a s) hp.symm).trans hc.eq_of_nhds
    have hm' : (unroll L M a s x).2 ∈ (atlasChart M v).source := mem_chart_source ℂ _
    rwa [he] at hm'
  obtain ⟨d,hd⟩ := translation M v _ hm
  let A := fun w : ℂ × ℂ ↦ unroll L M a s ((spaceChart L M a u).symm w)
  have he : (fun w ↦ ((A w).1,atlasChart M v (A w).2)) =ᶠ[𝓝 p]
      fun w ↦ w + (c,-correction L M a c + d) := by
    have hs : ContinuousAt (fun w : ℂ × ℂ ↦ w.2 - correction L M a c) p :=
      continuous_snd.continuousAt.sub continuousAt_const
    filter_upwards [hc,hs.eventually hd] with w h₁ h₂
    unfold A
    rw [spaceChart_symm,h₁]
    change (_,atlasChart M v (projection M (w.2 - correction L M a c))) = _
    rw [h₂]
    exact Prod.ext rfl (by simp [sub_eq_add_neg,add_assoc])
  exact ⟨(productChart L M a s).continuousAt hx,
    (((hasFDerivAt_id p).add_const (c,-correction L M a c+d)).congr_of_eventuallyEq
      he).hasFDerivWithinAt⟩

theorem local_product (x : Base L) :
    ∃ s : ℂ, x ∈ (atlasChart L s).source ∧
      (productChart L M a s).source = project L M a ⁻¹' (atlasChart L s).source ∧
      (productChart L M a s).target = (atlasChart L s).target ×ˢ univ ∧
      MDifferentiableOn K P (productChart L M a s) (productChart L M a s).source ∧
      MDifferentiableOn P K (productChart L M a s).symm (productChart L M a s).target ∧
      ∀ z y, project L M a ((productChart L M a s).symm (z,y)) = projection L z := by
  let s := ((covering L).surjective x).choose
  refine ⟨s,mem_chart_source ℂ x,rfl,?_,?_,?_,project_fiber L M a⟩
  · ext p
    exact ⟨fun h ↦ ⟨h,mem_univ _⟩,fun h ↦ h.1⟩
  · exact fun p hp ↦ (productChart_derivative L M a s p hp).mdifferentiableAt.mdifferentiableWithinAt
  · exact fun p _ ↦ (block_derivative L M a p).mdifferentiableAt.mdifferentiableWithinAt

/-- On the overlap each transition is locally constant in the base and
the same translation acts on the entire elliptic fiber. -/
theorem product_transition (s t z : ℂ) (h : z ∈ (atlasChart L s).target)
    (k : projection L z ∈ (atlasChart L t).source) :
    ∃ n : ℤ × ℤ, ∀ᶠ w in 𝓝 z, ∀ y : Base M,
      (w,y) ∈ ((productChart L M a s).symm.trans (productChart L M a t)).source ∧
      productChart L M a t (block L M a (w,y)) = (w + shift L n,y - Translations.period a n) := by
  obtain ⟨c,hc⟩ := translation L t z k
  have he : projection L c = 0 := by
    have hz := atlasChart_right L t k
    rw [hc.eq_of_nhds,map_add] at hz
    exact add_left_cancel (by rwa [add_zero] : projection L z + projection L c = projection L z + 0)
  obtain ⟨m,n,hn⟩ := PeriodPair.mem_lattice.mp (show c ∈ L.lattice from
    (QuotientAddGroup.eq_zero_iff (N := group L) _).mp he)
  have hn' : shift L (m,n) = c := by simpa [shift,zsmul_eq_mul] using hn
  refine ⟨(m,n),?_⟩
  filter_upwards [hc,(atlasChart L s).open_target.mem_nhds h,
    (covering L).continuous.continuousAt.preimage_mem_nhds
      ((atlasChart L t).open_source.mem_nhds k)] with w hw hw₁ hw₂
  intro y
  constructor
  · refine ⟨hw₁,?_⟩
    change project L M a (fiber L M a w y) ∈ (atlasChart L t).source
    rw [project_fiber]
    exact hw₂
  · change unroll L M a t (fiber L M a w y) = _
    have hx : atlasChart L t (projection L w) = w + shift L (m,n) := by rwa [hn']
    simp only [unroll,project_fiber,hx]
    rw [fiber,Homeomorph.apply_symm_apply,map_add,map_add,correction_shift]
    congr 1
    change y + projection M (correction L M a w) -
      (projection M (correction L M a w) + Translations.period a (m,n)) = _
    rw [← sub_sub,add_sub_cancel_right]

end NonlinearBKNMorphism.Examples.EllipticSections

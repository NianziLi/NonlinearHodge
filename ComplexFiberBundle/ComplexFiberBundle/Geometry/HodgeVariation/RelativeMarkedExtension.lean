import ComplexFiberBundle.Geometry.HodgeVariation.FiberHolomorphic

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  {B T : Type*} [TopologicalSpace B] [TopologicalSpace T]
  {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
  {p : Y → B} {q : Z → T}
  [∀ z, ChartedSpace ℂ (Fiber p z)] [∀ t, ChartedSpace ℂ (Fiber q t)]

variable {W V K L : Type*}
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup L] [NormedSpace ℂ L]
  [ChartedSpace W B] [ChartedSpace V T] [ChartedSpace K Y] [ChartedSpace L Z]
  {m : ∀ z, S ≃ₜ Fiber p z} {n : ∀ t, S ≃ₜ Fiber q t}
  {x : B} {y : T} {f : Fiber p x ≃ₜ Fiber q y}


namespace RelativeIso
variable (hm : RegularMark W K o m) (hn : RegularMark V L o n)
    (R : RelativeIso W V K L m n f)
    (a : R.U → DirectDiffeo o)
    (h : ∀ z : R.U, ∀ s, R.iso z (m z.val s) = n (R.base z.val) ((a z).e s))

variable [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ K] [FiniteDimensional ℂ L]

omit [FiniteDimensional ℂ W] [FiniteDimensional ℂ V] in
include hm hn h in
theorem smooth_change : ContMDiff ((𝓘(ℝ,W)).prod (𝓘(ℝ,Plane))) 𝓘(ℝ,Plane) ∞
    (fun z : R.U × S => (a z.1).e z.2) := by
  let g := fun z : R.U × S => (m z.1.val z.2).val
  have hg : ContMDiff ((𝓘(ℝ,W)).prod (𝓘(ℝ,Plane))) 𝓘(ℝ,K) ∞ g :=
    hm.smooth.comp ((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd)
  have e : (fun z : R.U × S => (a z.1).e z.2) = hn.ρ ∘ R.map ∘ g := by
    funext z
    change _ = hn.ρ (R.map (m z.1.val z.2).val)
    rw [R.agrees z.1,h,hn.inverse]
  rw [e]
  intro z
  have hz : p (g z) ∈ R.U := (m z.1.val z.2).property.symm ▸ z.1.property
  exact (hn.inverseSmooth _).comp z ((real_of_c1 (R.hol _ hz)).comp z (hg z))

include hm hn h in
theorem smooth_change_inverse : ContMDiff ((𝓘(ℝ,W)).prod (𝓘(ℝ,Plane))) 𝓘(ℝ,Plane) ∞
    (fun z : R.U × S => (a z.1).e.symm z.2) := by
  have hb : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ (fun b : R.U => R.base b.val) := by
    intro b
    exact (real_of_c1 (R.analytic b.val b.property)).comp b (contMDiff_subtype_val b)
  let g := fun z : R.U × S => (z.1.val,(n (R.base z.1.val) z.2).val)
  have hg : ContMDiff ((𝓘(ℝ,W)).prod (𝓘(ℝ,Plane))) ((𝓘(ℝ,W)).prod (𝓘(ℝ,L))) ∞ g :=
    (contMDiff_subtype_val.comp contMDiff_fst).prodMk
      (hn.smooth.comp ((hb.comp contMDiff_fst).prodMk contMDiff_snd))
  have e (z : R.U × S) : (a z.1).e.symm z.2 = hm.ρ (R.back (g z)) := by
    have he := h z.1 ((a z.1).e.symm z.2)
    rw [(a z.1).e.apply_symm_apply] at he
    change _ = hm.ρ (R.back (z.1.val,(n (R.base z.1.val) z.2).val))
    rw [R.back_agrees z.1,← he,(R.iso z.1).symm_apply_apply,hm.inverse]
  intro z
  obtain ⟨G,hG⟩ := R.back_hol z.1.val z.1.property (n (R.base z.1.val) z.2)
  have ha := real_of_product_c1 hG.self_of_nhds.1
  apply ((hm.inverseSmooth _).comp z (ha.comp z (hg z))).congr_of_eventuallyEq
  filter_upwards [(hg z).continuousAt.eventually hG] with w hw
  exact (e w).trans (congrArg hm.ρ (hw.2 (n (R.base w.1.val) w.2).property).symm)

omit [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ K] [FiniteDimensional ℂ L] [ChartedSpace Plane S]
    [∀ z, ChartedSpace ℂ (Fiber p z)] [∀ t, ChartedSpace ℂ (Fiber q t)] in
theorem back_near (u : Y) (hu : p u = x) :
    ∃ G : B × Z → Y, ∀ᶠ w in 𝓝 (x,R.map u),
      ContMDiffAt ((𝓘(ℂ,W)).prod (𝓘(ℂ,L))) 𝓘(ℂ,K) 1 G w ∧
      ∀ z, (p z,R.map z) = w → G w = z := by
  let t : R.U := ⟨x,R.mem⟩
  have he : R.map u = (R.iso t ⟨u,hu⟩).val := R.agrees t ⟨u,hu⟩
  obtain ⟨G,hG⟩ := R.back_hol x R.mem (R.iso t ⟨u,hu⟩)
  refine ⟨G,?_⟩
  rw [he]
  have hU : ∀ᶠ w in 𝓝 (x,(R.iso t ⟨u,hu⟩).val), w.1 ∈ R.U :=
    continuous_fst.continuousAt.eventually (R.U.isOpen.eventually_mem R.mem)
  filter_upwards [hG,hU] with w hw hm'
  refine ⟨hw.1,?_⟩
  rintro z rfl
  let b : R.U := ⟨p z,hm'⟩
  let v : Fiber p b.val := ⟨z,rfl⟩
  have hq : q (R.map z) = R.base (p z) :=
    (congrArg q (R.agrees b v)).trans (R.iso b v).property
  rw [hw.2 hq]
  change R.back (b.val,R.map v.val) = v.val
  rw [R.agrees b v,R.back_agrees b,(R.iso b).symm_apply_apply]

include hm hn R in
/-- A holomorphic relative isomorphism in smooth oriented trivializations
yields a total extension. Holomorphicity on the fibers, the smooth change
of markings in both directions and the local inverse are all conclusions. -/
theorem total_extension : ∃ H : TotalExtension W V K L o m n f, HasInverse H := by
  have choice (b : R.U) : ∃ a : DirectDiffeo o, ∀ s,
      R.iso b (m b.val s) = n (R.base b.val) (a.e s) :=
    change_of_marks (hm.direct _) (hn.direct _) (R.hol_fiber hm hn b) (R.inv_fiber hm hn b)
  choose a ha using choice
  exact ⟨{
    E := {
      U := R.U
      mem := R.mem
      base := R.base
      center := R.center
      analytic := R.analytic
      iso := R.iso
      hol := R.hol_fiber hm hn
      inv := R.inv_fiber hm hn
      atCenter := R.atCenter
      motion := a
      change := ha
      smooth := smooth_change hm hn R a ha
      inverseSmooth := smooth_change_inverse hm hn R a ha }
    map := R.map
    hol := R.hol
    agrees := R.agrees }, fun u hu => R.back_near u hu⟩

end RelativeIso

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
end

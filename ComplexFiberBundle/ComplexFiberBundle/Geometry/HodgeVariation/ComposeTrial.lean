import ComplexFiberBundle.Geometry.HodgeVariation.UniformMarkedClassification

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

section
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {A : Opens W} {B : Opens V} {x : A} {f : A → B}

private theorem trial_ambient_analytic
    (h : ∀ᶠ u in 𝓝 x, ContMDiffAt 𝓘(ℂ,W) 𝓘(ℂ,V) 1 f u)
    {F : W → V} (he : ∀ z : A, F z = (f z).val) :
    AnalyticAt ℂ F x.val := by
  let _ : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  obtain ⟨U,hU,hUo,hx⟩ := mem_nhds_iff.mp
    (show {u | ContMDiffAt 𝓘(ℂ,W) 𝓘(ℂ,V) 1 f u} ∈ 𝓝 x from h)
  refine differentiableOn_analyticOnNhd (A.isOpen.isOpenMap_subtype_val U hUo) ?_ _
    (mem_image_of_mem _ hx)
  rintro _ ⟨z,hz,rfl⟩
  have hd : ContMDiffAt 𝓘(ℂ,W) 𝓘(ℂ,V) 1 F z.val := by
    apply (contMDiffAt_subtype_iff (U := A) (x := z) (f := F)).mp
    rw [show (fun u : A => F u.val) = Subtype.val ∘ f from funext he]
    exact (contMDiff_subtype_val _).comp _ (hU hz)
  exact (hd.contDiffAt.differentiableAt (by simp)).differentiableWithinAt

/-- An open-set holomorphic germ, given in the open submanifold charts,
is smooth as a real germ. -/
theorem trial_real_smooth [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
    (h : ∀ᶠ u in 𝓝 x, ContMDiffAt 𝓘(ℂ,W) 𝓘(ℂ,V) 1 f u) :
    ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ f x := by
  let _ : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let F : W → V := Function.extend Subtype.val (Subtype.val ∘ f) (fun _ => 0)
  have he (z : A) : F z = (f z).val := Subtype.val_injective.extend_apply _ _ _
  have ha := trial_ambient_analytic h he
  apply (ContMDiffAt.subtypeVal_comp_iff B f x).mp
  rw [show Subtype.val ∘ f = fun z : A => F z.val from (funext he).symm]
  apply (contMDiffAt_subtype_iff (U := A) (x := x) (f := F)).mpr
  exact ((ha.contDiffAt (n := ∞)).restrict_scalars ℝ).contMDiffAt

end

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  {V L : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup L] [NormedSpace ℂ L]
  {W K : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  {B : Type*} [TopologicalSpace B] [ChartedSpace W B]
  {Y : Type u} [TopologicalSpace Y] [ChartedSpace K Y]
  {p : Y → B} [∀ z, ChartedSpace ℂ (Fiber p z)]
  {m : ∀ z, S ≃ₜ Fiber p z}

  {Q R : Patch.{u,v} V o} [ChartedSpace L Q.X] [ChartedSpace L R.X]
  {x : B} {y : Q.D} {z : R.D}
  {f : Fiber p x ≃ₜ Fiber Q.p y} {g : Fiber Q.p y ≃ₜ Fiber R.p z}

set_option maxHeartbeats 2400000
theorem compose_trial (H : TotalExtension W V K L o m Q.m f)
    (J : TotalExtension V V L L o Q.m R.m g)
    (hs : ∀ᶠ b in 𝓝 x, ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ H.E.base b) :
    Nonempty (TotalExtension W V K L o m R.m (f.trans g)) := by
  have ht : Tendsto H.E.base (𝓝 x) (𝓝 y) := by
    simpa only [H.E.center] using (H.E.analytic x H.E.mem).continuousAt.tendsto
  have he : ∀ᶠ u in 𝓝 x, u ∈ H.E.U ∧ H.E.base u ∈ J.E.U ∧
      ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ H.E.base u :=
    Filter.Eventually.and (H.E.U.isOpen.mem_nhds H.E.mem)
      ((ht.eventually (J.E.U.isOpen.mem_nhds J.E.mem)).and hs)
  obtain ⟨A,hA,hopen,hx⟩ := _root_.eventually_nhds_iff.mp he
  let U : Opens B := ⟨A,hopen⟩
  let i := fun b : U => (⟨b.val,(hA b.val b.property).1⟩ : H.E.U)
  let j := fun b : U => (⟨H.E.base b.val,(hA b.val b.property).2.1⟩ : J.E.U)
  have hi : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ i := by
    apply (ContMDiff.subtypeVal_comp_iff H.E.U _).mp
    exact contMDiff_subtype_val
  have hj : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ j := by
    apply (ContMDiff.subtypeVal_comp_iff J.E.U _).mp
    intro b
    exact (hA b.val b.property).2.2.comp b (contMDiff_subtype_val b)
  let iso := fun b : U => (H.E.iso (i b)).trans (J.E.iso (j b))
  have hmap (b : U) (w : Fiber p b.val) :
      J.map (H.map w.val) = (iso b w).val := by
    rw [H.agrees (i b) w]
    exact J.agrees (j b) _
  have hcenter (w : Fiber p x) :
      (iso ⟨x,hx⟩ w).val = (f.trans g w).val := by
    rw [← hmap ⟨x,hx⟩ w,H.agrees ⟨x,H.E.mem⟩ w,H.E.atCenter w,
       J.agrees ⟨y,J.E.mem⟩ (f w),J.E.atCenter (f w)]
    rfl
  refine ⟨{
    E := {
      U := U
      mem := hx
      base := J.E.base ∘ H.E.base
      center := (congrArg J.E.base H.E.center).trans J.E.center
      analytic := fun b hb => (J.E.analytic _ (hA b hb).2.1).comp b
        (H.E.analytic _ (hA b hb).1)
      iso := iso
      hol := fun b => MarkedMaps.hol_trans (H.E.hol (i b)) (J.E.hol (j b))
      inv := fun b => MarkedMaps.hol_trans (J.E.inv (j b)) (H.E.inv (i b))
      atCenter := hcenter
      motion := fun b => MarkedMaps.chain (H.E.motion (i b)) (J.E.motion (j b))
      change := ?_
      smooth := J.E.smooth.comp ((hj.comp contMDiff_fst).prodMk
        (H.E.smooth.comp ((hi.comp contMDiff_fst).prodMk contMDiff_snd)))
      inverseSmooth := H.E.inverseSmooth.comp ((hi.comp contMDiff_fst).prodMk
        (J.E.inverseSmooth.comp ((hj.comp contMDiff_fst).prodMk contMDiff_snd)))
    }
    map := J.map ∘ H.map
    hol := ?_
    agrees := hmap }⟩
  · intro b s
    exact (congrArg (J.E.iso (j b)) (H.E.change (i b) s)).trans
      (J.E.change (j b) _)
  · intro w hw
    let b : U := ⟨p w,hw⟩
    have hq : Q.p (H.map w) ∈ J.E.U := by
      have he := H.agrees (i b) ⟨w,rfl⟩
      change H.map w = _ at he
      rw [he,(H.E.iso (i b) _).property]
      exact (j b).property
    exact (J.hol _ hq).comp w (H.hol w (i b).property)

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
end

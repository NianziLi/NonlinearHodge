import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedMotions
import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseMap
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open private preferredAtlas from
  ComplexFiberBundle.Geometry.KahlerFibrations.CompactHolomorphicFlow
open private regular_congr from
  ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedComplexFlow
open private joint from ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedMotions

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  [CompactSpace Y] [T2Space Y]
  {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace T]

local notation "E" => Coord n

variable (a : AlbaneseMap n Y V T) (H : Subgroup (Bihol n Y))
    (hi : ∀ f, a.InKernel f → f ∈ H)
include hi

/-- Every real ray of a field annihilating the holomorphic one-forms
is a real one-parameter group in the Albanese kernel. -/
private theorem kernel_ray {W : holFields E Y} (h : KillsOneForms (patchField W))
    (M : Motion W) (c : ℂ) :
    ∃ g : ℝ → H, ∀ᶠ t : ℝ in 𝓝 0, ∀ y, (g t).val.e y = M.F (c * t,y) := by
  obtain ⟨F,hF⟩ := compactHolomorphicFlow (c • W)
  have hf : KillsOneForms F.W := by
    rw [hF]
    intro α hα p z hz
    have e : patchField (c • W) p z = c • patchField W p z :=
      map_smul (fderiv ℂ (reader p ∘ (chartAt E (p.param z)).symm)
        (chartAt E (p.param z) (p.param z))) c (W.val (p.param z))
    rw [e,map_smul,h α hα p z hz,smul_zero]
  refine ⟨fun t => ⟨F.φ t,hi _ (a.flow_inKernel F hf t)⟩,?_⟩
  exact (flow_agreement M c F hF).mono fun _ ht y => (ht y).symm

/-- Compose the real flows of W and iW. Their product agrees locally
with the complex flow on a common time neighborhood for the compact fiber. -/
theorem albaneseComplexFlow {W : holFields E Y} (h : KillsOneForms (patchField W)) :
    ∃ G : ℂ → H, G 0 = 1 ∧
      Regular E (fun p : ℂ × Y => (G p.1).val.e p.2) ∧
      Regular E (fun p : ℂ × Y => (G p.1).val.e.symm p.2) ∧
      ∀ y u v, fderiv ℂ (coordinates (fun p : ℂ × Y => (G p.1).val.e p.2) y)
        (0,origin E y) (u,v) = u • W.val y + v := by
  obtain ⟨M⟩ := glue preferredAtlas W
  obtain ⟨g,hg⟩ := kernel_ray a H hi h M 1
  obtain ⟨k,hk⟩ := kernel_ray a H hi h M Complex.I
  let G := fun t : ℂ => g t.re * k t.im
  have hsum : ∀ᶠ z in 𝓝 (0:ℂ), ∀ y ∈ (univ : Set Y),
      M.F (1 * z.re,M.F (Complex.I * z.im,y)) = M.F (z,y) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y _
    let p : ℂ × Y → ℂ × ℂ × Y := fun q => (1 * q.1.re,Complex.I * q.1.im,q.2)
    have lim : Tendsto p (𝓝 (0,y)) (𝓝 (0,0,y)) := by
      have hc : Continuous p := by unfold p; fun_prop
      simpa [p] using hc.tendsto (0,y)
    filter_upwards [lim.eventually (M.addition preferredAtlas y)] with q hq
    have e : (1:ℂ) * q.1.re + Complex.I * q.1.im = q.1 := by
      rw [one_mul,mul_comm Complex.I,Complex.re_add_im]
    simpa only [p,e] using hq
  have he : ∀ᶠ t in 𝓝 (0:ℂ), ∀ y, (G t).val.e y = M.F (t,y) := by
    have hr : Tendsto Complex.re (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_re.tendsto 0
    have hj : Tendsto Complex.im (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_im.tendsto 0
    filter_upwards [hr.eventually hg,hj.eventually hk,hsum] with t ht ht' hs y
    change (g t.re).val.e ((k t.im).val.e y) = _
    rw [ht',ht,hs y (mem_univ _)]
  have hz : G 0 = 1 :=
    Subtype.ext (bihol_ext fun y => (he.self_of_nhds y).trans (M.initial y))
  have hb : ∀ᶠ t in 𝓝 (0:ℂ), ∀ y, (G t).val.e.symm y = M.F (-t,y) := by
    filter_upwards [M.inverse preferredAtlas,he] with t ht ho y
    apply (G t).val.e.injective
    rw [Homeomorph.apply_symm_apply,ho,(ht y).2]
  have d := regular_congr (G := fun p : ℂ × Y => (G p.1).val.e p.2) M.regular he
  have b' : Regular E (fun p : ℂ × Y => M.F (-p.1,p.2)) :=
    (compose (-(ContinuousLinearMap.id ℂ ℂ)) regular_id M.regular).1
  refine ⟨G,hz,d.1,(regular_congr (G := fun p : ℂ × Y => (G p.1).val.e.symm p.2)
    b' hb).1,fun y u v => ?_⟩
  rw [(d.2 y).fderiv_eq,M.derivative]

private theorem kernel_product {d : ℕ} (W : Fin d → holFields E Y)
    (hW : ∀ i, KillsOneForms (patchField (W i))) (l : List (Fin d)) :
    ∃ F : (Fin d → ℂ) → H, F 0 = 1 ∧
      Regular E (fun p : (Fin d → ℂ) × Y => (F p.1).val.e p.2) ∧
      Regular E (fun p : (Fin d → ℂ) × Y => (F p.1).val.e.symm p.2) ∧
      ∀ y u v, fderiv ℂ (coordinates (fun p : (Fin d → ℂ) × Y => (F p.1).val.e p.2) y)
        (0,origin E y) (u,v) = (l.map fun i => u i • (W i).val y).sum + v := by
  induction l with
  | nil =>
    refine ⟨fun _ => 1,rfl,regular_id,regular_id,?_⟩
    intro y u v
    change fderiv ℂ (coordinates (Prod.snd : (Fin d → ℂ) × Y → Y) y)
      (0,origin E y) (u,v) = _
    rw [(coordinates_id y).fderiv_eq,fderiv_snd,List.map_nil,List.sum_nil,zero_add]
    rfl
  | cons i l ih =>
    obtain ⟨F,h0,hf,hb,hd⟩ := ih
    obtain ⟨G,hg0,hg,hg',hgd⟩ := albaneseComplexFlow a H hi (hW i)
    let p : (Fin d → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have e := compose p hf hg
    have b := compose p regular_id hg'
    refine ⟨fun u => G (u i) * F u,?_,e.1,
      (compose (ContinuousLinearMap.id ℂ _) b.1 hb).1,?_⟩
    · change G 0 * F 0 = _
      rw [hg0,h0,one_mul]
    · intro y u v
      exact (e.2 y u v).trans (by
        rw [hgd,hd,List.map_cons,List.sum_cons,add_assoc]
        rfl)

/-- Holomorphic motions in any subgroup containing the Albanese kernel,
with the prescribed infinitesimal fields and a jointly holomorphic inverse. -/
theorem albaneseMotions (d : ℕ) (W : Fin d → holFields E Y)
    (hW : ∀ i, KillsOneForms (patchField (W i))) :
    ∃ F : (Fin d → ℂ) → H, F 0 = 1 ∧
      (∀ᶠ p in 𝓝 (0 : Fin d → ℂ), ∀ y,
        MDifferentiableAt ((𝓘(ℂ,Fin d → ℂ)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E)
          (fun q : (Fin d → ℂ) × Y => (F q.1).val.e q.2) (p,y) ∧
        MDifferentiableAt ((𝓘(ℂ,Fin d → ℂ)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E)
          (fun q : (Fin d → ℂ) × Y => (F q.1).val.e.symm q.2) (p,y)) ∧
      ∀ y v, fderiv ℂ (fun p => chartAt E y ((F p).val.e y)) 0 v =
        ∑ i, v i • (W i).val y := by
  obtain ⟨F,h0,hf,hb,hd⟩ := kernel_product a H hi W hW Finset.univ.toList
  refine ⟨F,h0,?_,fun y v => ?_⟩
  · filter_upwards [joint hf,joint hb] with p hp hp' y
    exact ⟨hp y,hp' y⟩
  · let k := fun p : Fin d → ℂ => (p,origin E y)
    have dk : HasFDerivAt k (ContinuousLinearMap.inl ℂ (Fin d → ℂ) E) 0 :=
      (hasFDerivAt_id (𝕜 := ℂ) (0 : Fin d → ℂ)).prodMk (hasFDerivAt_const _ _)
    have e := ((hf.2 y).self_of_nhds.2.hasFDerivAt.comp (f := k) 0 dk)
    have de := DFunLike.congr_fun e.fderiv v
    simp only [Function.comp_def,coordinates,k,back_origin,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply] at de
    rw [de,hd,add_zero,← List.sum_toFinset _ Finset.univ.nodup_toList,Finset.toList_toFinset]

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end

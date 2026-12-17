import ComplexFiberBundle.Geometry.HodgeVariation.SliceTeichmuller
import ComplexFiberBundle.Geometry.HodgeVariation.BlockMarkedAtlas
import ComplexFiberBundle.Geometry.HodgeVariation.UniformMovingCoordinates

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff Classical
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
open SurfaceMarking SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas SurfaceMarking.MarkedClassification
open DiskParametrix DiskParametrix.ProductComparison
open OrbitDefect DeRhamCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u

variable {n : ℕ} {B : Opens (Coord n)} {S : Type u} [TopologicalSpace S]

open SurfaceMarking.MarkedPatch
variable [ChartedSpace SurfaceMarking.Plane S] {o : SurfaceOrientation S} {g : ℕ}


namespace RelativeCharts

variable (H : RelativeCharts B S) (A : UnifiedDiskPatch.{u,u} o g)
variable {t : B} {b : A.R.base}


theorem total_coordinates :
    letI := H.totalCharts
    letI := H.fiberCharts
    ∀ R : TotalExtension (Coord n) (ProductComparison.Parameter g) (Coord n × ℂ)
      (ProductComparison.Parameter g × ℂ) o (mark B S) A.toPatch.m (matchMark A t b),
      ∀ U : Set (Coord n), U ⊆ (B : Set (Coord n)) →
        (∀ z ∈ U, chooseParam t z ∈ R.E.U) →
        let d := pulledCharts (A.R.familyCharts A.m)
          (R.E.base ∘ chooseParam t) (R.E.motion ∘ chooseMotion R.E.U t R.E.mem)
        ∀ i (x : B), x.val ∈ U → ∀ s, s ∈ (d x.val i).source →
          ContMDiffAt 𝓘(ℂ,Coord n × ℂ) 𝓘(ℂ,ℂ) 1 (fun y : B × S => d y.1.val i y.2) (x,s) := by
  let _ := H.totalCharts
  let _ := H.fiberCharts
  intro R U _ hu d i q hx s hsi
  let x := q.val
  let v := chooseParam t
  let k := chooseMotion R.E.U t R.E.mem
  let c := pulledCharts (A.R.familyCharts A.m) (R.E.base ∘ v) (R.E.motion ∘ k)
  let F := fun p : B × S => (A.R.totalChart i (R.map p)).2
  have val (z : Coord n) (hz : v z ∈ R.E.U) (y : S) :
      R.map (v z,y) = (R.E.base (v z),A.m ((R.E.motion (k z)).e y)) := by
    have h : R.map ((k z).val,y) =
        (R.E.base (k z).val,A.m ((R.E.motion (k z)).e y)) :=
      (R.agrees (k z) (mark B S (k z).val y)).trans
        (congrArg Subtype.val (R.E.change (k z) y))
    rwa [show (k z).val = v z from chooseMotion_val _ _ _ hz] at h
  have mem : R.map (v x,s) ∈ (A.R.totalChart i).source := by
    rw [val x (hu x hx)]
    exact A.R.total_mem i _ hsi.2.2
  have nh : ∀ᶠ p in 𝓝 (v x,s), p.1 ∈ R.E.U ∧ R.map p ∈ (A.R.totalChart i).source :=
    (continuousAt_fst.eventually (R.E.U.isOpen.eventually_mem (hu x hx))).and
      ((R.hol (v x,s) (hu x hx)).continuousAt.eventually ((A.R.totalChart i).open_source.eventually_mem mem))
  have hf : ∀ᶠ p in 𝓝 (v x,s), ContMDiffAt 𝓘(ℂ,Coord n × ℂ) 𝓘(ℂ,ℂ) 1 F p := by
    filter_upwards [nh] with p hp
    let _ := A.R.totalCharts
    have hf := A.R.translated_forward b i (R.map p) hp.2
    have hv : ContMDiffAt 𝓘(ℂ,ProductComparison.Parameter g × ℂ) 𝓘(ℂ,ℂ) 1
        Prod.snd (((A.R.atParameter b).E i) (R.map p)) := contDiffAt_snd.contMDiffAt
    have hval : ContMDiffAt 𝓘(ℂ,ProductComparison.Parameter g × ℂ) 𝓘(ℂ,ℂ) 1
        (fun x : A.toPatch.X => (A.R.totalChart i x).2) (R.map p) :=
      hv.comp _ hf
    exact hval.comp p (R.hol p hp.1)
  have hx' : v x = q := choose_apply _ _
  have hn := nh
  rw [hx'] at hn
  have h0 := hf.self_of_nhds
  rw [hx'] at h0
  apply h0.congr_of_eventuallyEq
  filter_upwards [hn] with y hy
  have hv : v y.1.val = y.1 := choose_apply _ _
  have hy' := val y.1.val (by rw [hv]; exact hy.1) y.2
  rw [hv] at hy'
  dsimp only [F]
  rw [hy']
  change (A.R.totalChart i (R.E.base (v y.1.val), A.m ((R.E.motion (k y.1.val)).e y.2))).2 = _
  rw [hv]
  rfl

end RelativeCharts

namespace BlockStructure
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
open RelativeCharts

variable [CompactSpace S] [T2Space S] [PreconnectedSpace B]
  [IsManifold 𝓘(ℝ,SurfaceMarking.Plane) ∞ S]

theorem to_teichmuller (F : BlockStructure B S) (C : ∀ p, F.Patch p)
    (A : UnifiedDiskPatch.{u,u} o g) (t : B) (b : A.R.base)
    (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hJ : RealizesVertical (fun x => F.J x (t.val,chartAt SurfaceMarking.Plane x x))
      (A.R.marking A.m b)) :
    ∃ (φ : Coord n → A.R.base) (a : Coord n → DirectDiffeo o) (U : Set (Coord n)),
      φ t.val = b ∧ a t.val = MarkedMaps.unitMark o ∧ IsOpen U ∧ t.val ∈ U ∧
      U ⊆ (B : Set (Coord n)) ∧
      (∀ z ∈ U, ContMDiffAt 𝓘(ℂ,Coord n) 𝓘(ℂ,ProductComparison.Parameter g) 1 φ z) ∧
      MarkedMotion o U a ∧ SpatialHol U (pulledCharts (A.R.familyCharts A.m) φ a) ∧
      JointChange U (pulledCharts (A.R.familyCharts A.m) φ a) ∧
      (letI := (F.charts C).totalCharts
       let d := pulledCharts (A.R.familyCharts A.m) φ a
       ∀ i (x : B), x.val ∈ U → ∀ s, s ∈ (d x.val i).source →
          ContMDiffAt 𝓘(ℂ,Coord n × ℂ) 𝓘(ℂ,ℂ) 1 (fun y : B × S => d y.1.val i y.2) (x,s)) := by
  let H := F.charts C
  have hs := F.charts_smooth C
  have hc := F.constant_sections C
  have hY : ComplexAtlas (Fiber A.R.projection b) := A.toPatch.analytic b
  have hd : DirectMark o (A.R.marking A.m b) := A.toPatch.direct b
  obtain ⟨hf,hi⟩ := F.center_biholomorphic C t hY hd.smooth hd.inverse hJ
  let _ := H.totalCharts
  let _ := H.fiberCharts
  have he (s : S) : matchMark A t b (mark B S t s) = A.toPatch.m b s := rfl
  have hdir : DirectMark o (A.R.marking A.m b) := A.toPatch.direct b
  let hm := H.regular_of_iso t hs hdir (matchMark A t b) hf hi he
  obtain ⟨R⟩ := A.trial_at hg h2 H.projection_holomorphic.continuous hm
    (H.regular_trial t) (matchMark A t b) hf hi
  obtain ⟨hφ,ha,U,ho,ht,hU,hu,hp,hm'⟩ := param_motion (Q := A.toPatch) R.E he
  refine ⟨R.E.base ∘ chooseParam t,R.E.motion ∘ chooseMotion R.E.U t R.E.mem,U,
    hφ,ha,ho,ht,hU,hp,hm',H.motion_coordinates A hs hc R U hU hu,?_⟩
  exact ⟨joint_pulled A ho hp _,H.total_coordinates A R U hU hu⟩

end BlockStructure

end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end

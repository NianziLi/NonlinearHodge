import ComplexFiberBundle.Geometry.HodgeVariation.MarkingFromTrial
import ComplexFiberBundle.Geometry.HodgeVariation.BlockOrientation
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

abbrev matchMark (t : B) (b : A.R.base) :=
  (mark B S t).symm.trans (A.R.marking A.m b)

theorem motion_coordinates (hs : H.Smooth)
    (hc : ∀ s : S, letI := H.totalCharts
       ContMDiff 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n × ℂ) 1 (fun z : B => (z,s))) :
    letI := H.totalCharts
    letI := H.fiberCharts
    ∀ R : TotalExtension (Coord n) (ProductComparison.Parameter g) (Coord n × ℂ)
      (ProductComparison.Parameter g × ℂ) o (mark B S) A.toPatch.m (matchMark A t b),
      ∀ U : Set (Coord n), U ⊆ (B : Set (Coord n)) →
        (∀ z ∈ U, chooseParam t z ∈ R.E.U) →
        SpatialHol U (pulledCharts (A.R.familyCharts A.m)
          (R.E.base ∘ chooseParam t) (R.E.motion ∘ chooseMotion R.E.U t R.E.mem)) := by
  let _ := H.totalCharts
  let _ := H.fiberCharts
  intro R U hU hu i x hx s hsi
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
  have hv : ContinuousAt (fun y : Coord n × S => (v y.1,y.2)) (x,s) :=
    ((choose_smooth t (hU hx)).continuousAt.comp (f := Prod.fst) (x := (x,s)) continuousAt_fst).prodMk continuousAt_snd
  have eqn : ∀ᶠ y in 𝓝 (x,s), y.2 ∈ (c y.1 i).source ∧ c y.1 i y.2 = F (v y.1,y.2) := by
    filter_upwards [hv.eventually nh] with y hy
    have hm := hy.2
    rw [val y.1 hy.1] at hm
    refine ⟨⟨mem_univ _,mem_univ _,(A.R.total_mem_iff i _).mp hm⟩,?_⟩
    dsimp only [F]
    rw [val y.1 hy.1]
    rfl
  have eq : ∀ᶠ y in 𝓝 x, c y i s = F (v y,s) :=
    ((show ContinuousAt (fun y : Coord n => (y,s)) x from
      continuousAt_id.prodMk continuousAt_const).eventually eqn).mono fun _ h => h.2
  obtain ⟨hr,hd⟩ := H.hol_in_marking hs hc t (hU hx) hf
  exact ⟨eqn.mono fun _ h => h.1,hr.congr_of_eventuallyEq (eqn.mono fun _ h => h.2),
    hd.congr_of_eventuallyEq eq⟩

end RelativeCharts
end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end

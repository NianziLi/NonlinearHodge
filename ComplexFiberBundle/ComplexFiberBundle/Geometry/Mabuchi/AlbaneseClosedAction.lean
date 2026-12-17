import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseReductivity
import ComplexFiberBundle.Geometry.Mabuchi.PolarizedGeodesicOrbit
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open ComplexFiberBundle.Algebra.LieGroups
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter

open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.Orbit
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.FixedMetric
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.Mabuchi

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]


open scoped Pointwise

open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
variable {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace T]
  {a : AlbaneseMap n Y V T}
omit [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] in
private theorem evaluationAtInverse [IsTopologicalGroup G.carrier] (A : Action n Y (complexFrame G))
    (P : LieChart G.carrier G.model)
    (hp : ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ P.e.symm 0)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    ContDiffAt ℂ ∞ (actionCoordinate P (fun u => A.act u⁻¹) c) (0,z) := by
  let I := 𝓘(ℂ,G.model)
  let C := complexFrame G
  let f (x : G.model) : G.carrier := (P.e.symm x)⁻¹
  have h₀ : f 0 = 1 := by
    dsimp only [f]
    rw [P.symm_zero]
    exact inv_one

  have hf : ContMDiffAt I I ∞ f 0 := hp.inv
  let d := fun x => C.read (f x)
  have hr : ContMDiffAt I I ∞ C.read (f 0) := by
    rw [h₀]
    let e := chartAt G.model (1 : G.carrier)
    have he : ContMDiffOn I I ∞ e e.source := contMDiffOn_chart
    have hs : ContMDiffAt I I ∞ (fun x => x - e 1) (e 1) :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.sub contDiffAt_const)
    exact hs.comp 1 (he.contMDiffAt (e.open_source.mem_nhds (mem_chart_source _ _)))
  have hd : ContDiffAt ℂ ∞ d 0 := contMDiffAt_iff_contDiffAt.mp (hr.comp 0 hf)
  let j := fun p : G.model × Coord n => (d p.1,p.2)
  have hj : ContDiffAt ℂ ∞ j (0,z) :=
    (hd.comp (0,z) contDiffAt_fst).prodMk contDiffAt_snd
  have ha : ContDiffAt ℂ ∞ (A.eval c) (j (0,z)) := by
    change ContDiffAt ℂ ∞ (A.eval c) (C.read (f 0),z)
    rw [h₀,C.read_one]
    exact A.eval_reg c z hz
  apply (ha.comp (0,z) hj).congr_of_eventuallyEq
  have hm : Tendsto (fun p : G.model × Coord n => f p.1) (𝓝 (0,z)) (𝓝 1) := by
    have h := hf.continuousAt.tendsto.comp (continuous_fst.tendsto ((0,z) : G.model × Coord n))
    rwa [h₀] at h
  have ht : Tendsto (fun p : G.model × Coord n => (A.act (f p.1)).e (c.param p.2))
      (𝓝 (0,z)) (𝓝 (c.param z)) := by
    have h := (A.cont.tendsto (1,c.param z)).comp (hm.prodMk_nhds
      ((c.hol z hz).continuousAt.tendsto.comp (continuous_snd.tendsto ((0,z) : G.model × Coord n))))
    rw [A.one] at h
    exact h
  have hz' : c.param z ∈ chartSet c := ⟨z,hz,rfl⟩
  filter_upwards [hm.eventually C.pt_read,ht.eventually (c.openImage.mem_nhds hz')] with t hi hv
  change recover c ((A.act (f t.1)).e (c.param t.2)) =
    reader c ((A.act (C.pt (C.read (f t.1)))).e (c.param t.2))
  rw [show C.pt (C.read (f t.1)) = f t.1 from hi]
  obtain ⟨u,hu,he⟩ := hv
  change c.param u = (A.act (f t.1)).e (c.param t.2) at he
  rw [← he,(recover_spec c u hu).1]
  exact ((Classical.choose_spec (patchInverse c)).1 u hu).symm

/-- The inverse action has the same stabilizer, now viewed as an action
in the orbit calculus. -/
theorem closedAction [IsTopologicalGroup G.carrier] [ConnectedSpace G.carrier] (A : Action n Y (complexFrame G))
    (om : Forms n Y) :
    ∃ P : LieChart G.carrier G.model,
      P.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,G.model) ∞ G.carrier ∧
      ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ P.e.symm 0 ∧
      ∃ W : HolAction P n Y, (∀ g, W.back g = A.act g⁻¹) ∧
        W.stabilizer om = stabilizer A om := by
  obtain ⟨P,hP,hp⟩ := centeredOrbitChart G
  let v := fun g : G.carrier => underlyingMap (A.act g)
  let b := fun g : G.carrier => A.act g⁻¹

  have hv := A.embedding
  have hb := A.closed
  have hbo (y : Y) : (b 1).e y = y := by
    change (A.act (1 : G.carrier)⁻¹).e y = y
    rw [inv_one,A.one]
  have hbm (g h : G.carrier) (y : Y) :
      (b (g*h)).e y = (b h).e ((b g).e y) := by
    change (A.act (g * h)⁻¹).e y = _
    rw [mul_inv_rev,A.mul]
  have haut (g : G.carrier) : AutZero (b g) := by
    refine ⟨range v,isPreconnected_range hv.continuous,?_,⟨1,?_⟩,⟨g⁻¹,rfl⟩⟩
    · rintro _ ⟨u,rfl⟩
      exact ⟨A.act u,rfl⟩
    · ext y
      exact A.one y
  have he : IsEmbedding (fun g => underlyingMap (b g)) :=
    hv.comp (Homeomorph.inv G.carrier).isEmbedding
  have hcl (u : Bihol n Y) (_ : AutZero u)
      (hu : underlyingMap u ∈ closure (range (fun g => underlyingMap (b g)))) :
      ∃ g, (b g).e = u.e := by
    have sub : range (fun g => underlyingMap (b g)) ⊆ range v := by
      rintro _ ⟨g,rfl⟩
      exact ⟨g⁻¹,rfl⟩
    obtain ⟨g,hg⟩ := hb u (closure_mono sub hu)
    refine ⟨g⁻¹,?_⟩
    change (A.act (g⁻¹)⁻¹).e = u.e
    rw [inv_inv,hg]
  have hj : Continuous (fun p : G.carrier × Y => (b p.1).e p.2) :=
    A.cont.comp (continuous_fst.inv.prodMk continuous_snd)
  let W : HolAction P n Y := {
    back := b
    aut := haut
    one := hbo
    mul := hbm
    embedding := he
    closed := hcl
    joint := hj
    regular := fun c z hz => by
      have h := evaluationAtInverse A P hp c z hz
      exact ⟨h.restrict_scalars ℝ,h.differentiableAt (by simp)⟩ }
  have hw : W.stabilizer om = stabilizer A om := by
    ext g
    change g⁻¹ ∈ stabilizer A om ↔
      g ∈ stabilizer A om
    exact (stabilizer A om).inv_mem_iff

  exact ⟨P,hP,hp,W,fun _ => rfl,hw⟩

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end

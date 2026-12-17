import ComplexFiberBundle.Geometry.FlatBundles.FiberwiseFlatMorphisms

/-! The complex structure on an actual level set identified by a product chart. -/

open Filter Set CategoryTheory
open scoped Manifold ContDiff Topology
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.FlatCharts
open NzLean.HolomorphicConnections.Lemma320

noncomputable section

namespace ComplexFiberBundle.Geometry.FlatBundles.RiemannHilbert

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u

variable {S : ComplexManifold.{u}} (X Y : CompleteBundle S)

namespace Pullback

variable {F : Type u} [TopologicalSpace F] (M : ComplexManifold.{u}) (e : F ≃ₜ M.carrier)

/-- Pull the complex atlas back across a homeomorphism, including
when the fiber is empty. -/
abbrev charts : ChartedSpace M.model F where
  atlas := {e.toOpenPartialHomeomorph.trans (chartAt M.model (e x)) | x : F}
  chartAt x := e.toOpenPartialHomeomorph.trans (chartAt M.model (e x))
  mem_chart_source x := ⟨mem_univ _,mem_chart_source M.model (e x)⟩
  chart_mem_atlas x := ⟨x,rfl⟩

theorem manifold :
    letI := charts M e
    IsManifold 𝓘(ℂ,M.model) ⊤ F := by
  let := charts M e
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  let a := chartAt M.model (e x)
  let b := chartAt M.model (e y)
  let u := e.toOpenPartialHomeomorph.trans a
  let v := e.toOpenPartialHomeomorph.trans b
  have d : ContDiffOn ℂ ⊤ (fun z => b (a.symm z)) (a.symm.trans b).source := by
    apply contMDiffOn_iff_contDiffOn.mp
    have da : ContMDiffOn 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) ⊤ a.symm a.target :=
      contMDiffOn_chart_symm (x := e x)
    have db : ContMDiffOn 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) ⊤ b b.source :=
      contMDiffOn_chart (x := e y)
    exact db.comp (da.mono (show (a.symm.trans b).source ⊆ a.target from inter_subset_left))
      (fun _ h => h.2)
  have sub : (u.symm.trans v).source ⊆ (a.symm.trans b).source := by
    intro z hz
    have h : e (e.symm (a.symm z)) ∈ b.source := hz.2.2
    rw [e.apply_symm_apply] at h
    exact ⟨hz.1.1,h⟩
  have he : ContDiffOn ℂ ⊤ (u.symm.trans v) (u.symm.trans v).source := by
    apply (d.mono sub).congr
    intro z _
    change b (e (e.symm (a.symm z))) = b (a.symm z)
    rw [e.apply_symm_apply]
  simpa only [u,v,a,b,mfld_simps] using he

/-- With the induced structure the identifying map is biholomorphic. -/
theorem both :
    letI := charts M e
    MDifferentiable 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) e ∧
      MDifferentiable 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) e.symm := by
  let := charts M e
  let : IsManifold 𝓘(ℂ,M.model) ⊤ F := manifold M e
  constructor
  · intro x
    let a := chartAt M.model (e x)
    let u := chartAt M.model x
    have hx := mem_chart_source M.model (e x)
    have da := (mdifferentiable_chart (I := 𝓘(ℂ,M.model)) (e x)).mdifferentiableAt_symm
      (a.map_source hx)
    have du := (mdifferentiable_chart (I := 𝓘(ℂ,M.model)) x).mdifferentiableAt
      (mem_chart_source M.model x)
    have da' : MDifferentiableAt 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) a.symm (u x) := da
    apply (da'.comp x du).congr_of_eventuallyEq
    filter_upwards [e.continuous.continuousAt.eventually (a.open_source.eventually_mem hx)]
      with y hy
    exact (a.left_inv hy).symm
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    let a := chartAt M.model (e x)
    let u := chartAt M.model x
    have hx := mem_chart_source M.model (e x)
    have da := (mdifferentiable_chart (I := 𝓘(ℂ,M.model)) (e x)).mdifferentiableAt hx
    have du : MDifferentiableAt 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) u.symm (a (e x)) :=
      (mdifferentiable_chart (I := 𝓘(ℂ,M.model)) x).mdifferentiableAt_symm
        (u.map_source (mem_chart_source M.model x))
    apply (du.comp (e x) da).congr_of_eventuallyEq
    filter_upwards [a.open_source.mem_nhds hx] with z hz
    exact congrArg e.symm (a.left_inv hz).symm

variable [T2Space F] [SecondCountableTopology F]

def object : ComplexManifold.{u} where
  carrier := F
  model := M.model
  charted := charts M e
  smoothAtlas := manifold M e

def iso : object M e ≅ M where
  hom := ⟨e,(both M e).1⟩
  inv := ⟨e.symm,(both M e).2⟩
  hom_inv_id := ComplexManifold.HolomorphicMap.ext fun x => e.symm_apply_apply x
  inv_hom_id := ComplexManifold.HolomorphicMap.ext fun y => e.apply_symm_apply y

end Pullback

end ComplexFiberBundle.Geometry.FlatBundles.RiemannHilbert

end

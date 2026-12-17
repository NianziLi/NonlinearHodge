import ComplexFiberBundle.Geometry.KahlerFibrations.ConnectedPolarizationOrbit
import ComplexFiberBundle.Geometry.KahlerFibrations.ExtendConnected
import ComplexFiberBundle.Geometry.KahlerFibrations.FinitePolarizedChanges

noncomputable section
open Filter Set Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
namespace Component

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
    {ι : Type u} {L : LineAtlas n Y ι} {Ω η : Forms n Y} {U : TopologicalSpace.Opens Y}

omit [IsManifold 𝓘(ℂ,Coord n) ⊤ Y] in
/-- A pullback identity on an open submanifold can be read in any ambient
patch at a point of the submanifold, even if the patch crosses components. -/
theorem change_of_extension (hU : IsClosed (U : Set Y)) (ho : Kahler Ω)
    (he : Kahler η) (g : polarizedGroup (line U L))
    (h : pull g.val (form U Ω) = form U η)
    (b : Patch n Y) (x : Coord n) (hx : x ∈ b.dom) (hy : b.param x ∈ U) :
    Ω (move (extend hU g).val b) x = η b x := by
  let a : U := ⟨b.param x,hy⟩
  let c := down b a
  have hx' : x ∈ c.dom := ⟨hx,hy⟩
  have hb : (up c).param =ᶠ[𝓝 x] b.param := by
    filter_upwards [c.openDom.mem_nhds hx'] with z hz
    exact down_val b a hz.2
  have hm : (move (extend hU g).val b).param =ᶠ[𝓝 x] (up (move g.val c)).param := by
    filter_upwards [hb] with z hz
    exact (congrArg (extend hU g).val.e hz.symm).trans (extend_in hU g (c.param z))
  exact (germ ho (c := move (extend hU g).val b) (d := up (move g.val c)) hx hx' hm).trans
    ((congrFun (congrFun h c) x).trans (germ he (c := up c) (d := b) hx' hx hb))

variable [CompactSpace Y] [T2Space Y]

/-- Each connected component has a liftable solution equal to the identity
everywhere else. Its scalar constants need not be identified in advance. -/
theorem local_change (ho : Kahler Ω) (hL : InChernClass L Ω)
    {c : ℝ} (hc : ∀ b : Patch n Y, ∀ x ∈ b.dom, CscK.scalar (Ω b) x = c)
    (he : Kahler η) (hη : InChernClass L η)
    (hd : ∃ d : ℝ, ∀ b : Patch n Y, ∀ x ∈ b.dom, CscK.scalar (η b) x = d)
    (y : Y) : Change L Ω η (connectedComponent y) := by
  let : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace (Coord n) Y
  let U : TopologicalSpace.Opens Y := ⟨connectedComponent y,isOpen_connectedComponent⟩
  have hU : IsClosed (U : Set Y) := isClosed_connectedComponent
  let : CompactSpace U := isCompact_iff_compactSpace.mp hU.isCompact
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let := actionTopology (evalGroup (polarizedGroup L))
  let := actionTopology (evalGroup (polarizedGroup (line U L)))
  obtain ⟨d,hd⟩ := hd
  obtain ⟨g,hg,h⟩ := connected_orbit (kahler U ho) (chern U ho hL) (c := c)
    (fun b x hx => hc (up b) x hx) (kahler U he) (chern U he hη)
    ⟨d,fun b x hx => hd (up b) x hx⟩
  exact ⟨extend hU g,extend_component hU g hg,fun _ hx => extend_out hU g hx,
    change_of_extension hU ho he g h⟩

/-- The full compact-open group acts through its identity component on the
entire cscK locus of the polarization. No connectedness assumption on Y is used. -/
theorem polarized_orbit (ho : Kahler Ω) (hL : InChernClass L Ω)
    {c : ℝ} (hc : ∀ b : Patch n Y, ∀ x ∈ b.dom, CscK.scalar (Ω b) x = c)
    (he : Kahler η) (hη : InChernClass L η)
    (hd : ∃ d : ℝ, ∀ b : Patch n Y, ∀ x ∈ b.dom, CscK.scalar (η b) x = d) :
    letI := actionTopology (evalGroup (polarizedGroup L))
    ∃ g : polarizedGroup L, g ∈ connectedComponent (1 : polarizedGroup L) ∧
      pull g.val Ω = η :=
  assemble ho he (local_change ho hL hc he hη hd)

end Component
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end

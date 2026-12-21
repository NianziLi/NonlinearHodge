import NonlinearBKNMorphism.Geometry.HodgeVariation.MovingDiskLimits
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContinuousMap unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

namespace Brody
variable {S : Type v} [MetricSpace S] {A ι : Type*} [TopologicalSpace A]
  {D : A → Curve.{u,v} S} {p : Filter ι} [p.NeBot] {b : ι → A} {a : A}
  {f : ι → ℂ → S} {g : ℂ → S} {δ : ℝ}

variable [CompactSpace S] {d : ℕ}

theorem limit_constant (hD : HasGenus S d) (h2 : 2 ≤ d)
    (hb : Tendsto b p (𝓝 a)) (hg : ∀ z, Tendsto (fun i => f i z) p (𝓝 (g z)))
    (hs : Small D b f p δ) (hδ : 0 < δ) (hR : Radius D a δ) (z w : ℂ) :
    g z = g w := by
  let m := (D a).mark
  have hc : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨e,M,_,he⟩ := hR (g t)
    exact (limit_in_chart hb hg hs (e := e) (s := g t) (M := M) he
      (show dist (g t) (g t) < δ/2 by simpa only [dist_self] using half_pos hδ)).2.2.1
  have h : Controlled (m ∘ g) := by
    intro x
    obtain ⟨s,rfl⟩ := m.surjective x
    obtain ⟨e,M,_,he⟩ := hR s
    refine ⟨e a,8*M,?_⟩
    have he' : Filter.map m (𝓝 s) = 𝓝 (m s) := m.map_nhds_eq s
    rw [← he',eventually_map]
    filter_upwards [Metric.ball_mem_nhds s (half_pos hδ)] with t ht
    have het : t ∈ Metric.closedBall s δ :=
      (Metric.mem_ball.mp ht).le.trans (half_le_self hδ.le)
    refine ⟨(he.self_of_nhds _ het).1,?_⟩
    intro u hu
    have hu' : g u = t := m.injective hu
    have hbnd : dist (g u) s < δ/2 := hu'.symm ▸ Metric.mem_ball.mp ht
    have hlim := limit_in_chart hb hg hs (e := e) (s := s) (M := M) he hbnd
    exact ⟨hlim.1,hlim.2.1⟩
  let _ := m.compactSpace
  let _ := m.t2Space
  have hd := periodsThroughMarking m hD
  let _ : ConnectedSpace (D a).X := hd.1
  exact m.injective (controlledConstant (D a).atlas (geometricGenusOfSurfaceGenus (D a).atlas hd h2)
    (m.continuous.comp hc) h z w)

/-- Simultaneous pointwise limits, without countability assumptions on
the space of all maps. The witness of the fixed oscillation also converges. -/
theorem no_oscillation (hD : HasGenus S d) (h2 : 2 ≤ d)
    {b : ℕ → A} {f : ℕ → ℂ → S}
    (hb : Tendsto b atTop (𝓝 a)) (hs : Small D b f atTop δ)
    (hδ : 0 < δ) (hR : Radius D a δ) {ρ : ℝ} (hρ : 0 < ρ)
    (ht : ∀ i, ∃ t ∈ Metric.closedBall (0:ℂ) 1, ρ ≤ dist (f i 0) (f i t)) : False := by
  choose t ht hd using ht
  let p := Ultrafilter.of (atTop : Filter ℕ)
  have hp : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let g := (p.map f).lim
  have hg : Tendsto f (p : Filter ℕ) (𝓝 g) := (p.map f).le_nhds_lim
  let y := (p.map fun i => f i (t i)).lim
  have hy : Tendsto (fun i => f i (t i)) (p : Filter ℕ) (𝓝 y) :=
    (p.map fun i => f i (t i)).le_nhds_lim
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:ℂ) 1).ultrafilter_le_nhds
    (p.map t) (le_principal_iff.mpr (by
      rw [Ultrafilter.coe_map,mem_map]
      exact Filter.univ_mem' ht))
  have hz' : Tendsto t (p : Filter ℕ) (𝓝 z) := hz
  have hs' : Small D b f (p : Filter ℕ) δ := fun z => (hs z).filter_mono hp
  have hh := tendsto_pi_nhds.mp hg
  obtain ⟨e,M,_,he⟩ := hR (g z)
  have hlim := limit_in_chart (hb.mono_left hp) hh hs' (e := e) (s := g z) (M := M)
    he (show dist (g z) (g z) < δ/2 by simpa only [dist_self] using half_pos hδ)
  have heq : g 0 = y := (limit_constant hD h2 (hb.mono_left hp) hh hs' hδ hR 0 z).trans
    (hlim.2.2.2 t hz' y hy).symm
  have h₀ : ρ ≤ dist (g 0) y := ge_of_tendsto' ((hh 0).dist hy) hd
  rw [heq,dist_self] at h₀
  exact hρ.not_ge h₀

end Brody
end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
end

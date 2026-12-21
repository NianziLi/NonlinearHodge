import NonlinearBKNMorphism.Geometry.Correspondence.AnticanonicalCharts
import NonlinearBKNMorphism.Geometry.Correspondence.HyperplanePositive
import NonlinearBKNMorphism.Geometry.Correspondence.KahlerOfForm
import NonlinearBKNMorphism.Geometry.Correspondence.PositiveSections

/-!
# Ample anticanonical line implies the positive metric hypothesis

A finite system of holomorphic sections of a positive tensor power of
the anticanonical bundle gives the projective embedding. Its hyperplane
metric has positive curvature. The positive real tensor root of this
metric has curvature equal to 1/n times the hyperplane form.
-/

noncomputable section
namespace NonlinearBKNMorphism.Rechart

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open Graphs.Suspension.PathCover RicciVolume ProjectiveMonodromy
open Bochner Coupling.Global
open scoped Manifold ContDiff Topology
attribute [local instance] realModel realTower realManifold
set_option maxHeartbeats 1200000

variable {K : KahlerBase.{0}} (L : ReductiveOfKahlerType K)

/-- A positive tensor power gives an embedding by holomorphic sections.
The coordinates are expressed in the tangent frame of each chart. -/
def AmpleAnticanonical : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (I : Type) (_ : Fintype I) (c : Coordinates L.Y I),
    AnticanonicalSections L c n

theorem positive_of_embedding {I : Type} [Fintype I] (c : Coordinates L.Y I)
    {n : ℕ} (hn : 0 < n) (hc : AnticanonicalPower L c n) : PositiveAnticanonical L := by
  let Ω := c.hyperplaneLine.c₁
  have hΩ : Subfibrations.Hermitian (baseComplex L.Y.model L.Y.carrier) Ω :=
    ⟨c.hyperplaneLine.smooth_c₁,c.hyperplaneLine.type_c₁,
      fun z hz => hyperplane_positive L c z.1 z.2 hz⟩
  let g := MatrixMetric.tensorOfForm L Ω
  have hg : SuspendedMetric.Kahler L.Y g :=
    MatrixMetric.form_kahler L Ω hΩ c.hyperplaneLine.closed_c₁
  have h := root_smooth L c g hg (standardFrame L) hn hc
  refine ⟨g,_,(n : ℝ)⁻¹,hg,h,inv_pos.mpr (by exact_mod_cast hn),?_⟩
  exact root_density L c g hg (standardFrame L) hn hc (fun _ _ _ => rfl)

/-- The Fano positivity input obtained from ampleness, without any
invariance hypothesis or Einstein metric. -/
theorem positive_of_ample (h : AmpleAnticanonical L) : PositiveAnticanonical L := by
  obtain ⟨n,hn,I,inst,c,hc⟩ := h
  exact positive_of_embedding L c hn (power_of_sections L c hc)

end NonlinearBKNMorphism.Rechart

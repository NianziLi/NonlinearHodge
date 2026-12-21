import NonlinearBKNMorphism.Geometry.Correspondence.AverageKernelExistence
import NonlinearBKNMorphism.Geometry.Correspondence.AffineCompactness
import NonlinearBKNMorphism.Geometry.Correspondence.DolbeaultPoint
import NonlinearBKNMorphism.Geometry.Correspondence.VolumeLimits
import NonlinearBKNMorphism.Geometry.Correspondence.LocalLimit

/-!
# From local integral convergence to the smooth scalar equation

A single ultrafilter is used on all coordinate disks. The limit in the
smaller balls is the sum of a holomorphic function and a smooth potential.
Uniqueness in integral norm identifies these germs on chart overlaps.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler
open Filter Set Metric MeasureTheory
open scoped Manifold ContDiff Topology Pointwise

namespace NonlinearBKNMorphism.ProjectiveMonodromy
open Vanishing.Scalar Coupling.Global Bochner
universe u
attribute [local instance] covectorReal covectorTower covectorManifold
  covectorMeasurable covectorBorel covectorSpace covectorBorelSpace

variable {Y : ComplexManifold.{u}}
local notation "E" => Y.model
local notation "X" => Y.carrier

local notation "R" => 𝓘(ℝ,E)
local notation "τ" => Module.Basis.addHaar (realReference E)
local instance diskRealDim : FiniteDimensional ℝ Y.model :=
  FiniteDimensional.trans ℝ ℂ Y.model

variable {α : Y.carrier → Y.model →L[ℝ] ℂ}

variable {g : SuspendedMetric.Tensor Y} (h : SuspendedMetric.Kahler Y g)
  [CompactSpace Y.carrier]

namespace PotentialDisk

variable (d : PotentialDisk (Y := Y) α)

def error (f : X → ℂ) (t : ℝ) : ℝ :=
  ∫ z in d.large, ‖barPart (fderiv ℝ (f ∘ d.e.symm) z) -
    t • inParameter α d.e.symm z‖ ∂τ

omit [CompactSpace Y.carrier] in
theorem smooth_pull {f : X → ℂ} (hf : ContMDiff R 𝓘(ℝ,ℂ) ∞ f)
    (z : E) (hz : z ∈ d.large) : ContDiffAt ℝ ∞ (f ∘ d.e.symm) z := by
  have hs : ContMDiffOn R R ∞ d.e.symm d.e.target := contMDiffOn_chart_symm
  exact contMDiffAt_iff_contDiffAt.mp ((hf _).comp z
    (hs.contMDiffAt (d.e.open_target.mem_nhds (d.in_target hz))))

variable {f : ℕ → Y.carrier → ℂ} {t : ℕ → ℝ} {l : Ultrafilter ℕ} {a : ℝ}

theorem model_limit (hf : ∀ n, ContMDiff R 𝓘(ℝ,ℂ) ∞ (f n))
    (ht : ∀ n, t n ∈ Ioc (0 : ℝ) 1) (ha : Tendsto t (l : Filter ℕ) (𝓝 a))
    (hb : ∀ n, (∫ y, ‖f n y‖ ∂h.scalarVolume) ≤ 1)
    (hz : Tendsto (fun n => d.error (f n) (t n)) (l : Filter ℕ) (𝓝 0)) :
    ∃ b : E → ℂ, (∀ z ∈ ball d.z d.radius, ContDiffAt ℝ ∞ b z ∧
      barPart (fderiv ℝ b z) = a • inParameter α d.e.symm z) ∧
      ContinuousOn b d.small ∧
      Tendsto (fun n => ∫ y in d.e.symm '' d.small, ‖f n y - b (d.e y)‖ ∂h.scalarVolume)
        (l : Filter ℕ) (𝓝 0) := by
  obtain ⟨k⟩ := AveragingKernel.exists_kernel τ d.pos
  obtain ⟨C,_,hC⟩ := h.chart_norm_bound d.center d.large d.compact_large d.in_target
  have he : Tendsto (fun n => ∫ z in d.large,
      ‖barPart (fderiv ℝ (f n ∘ d.e.symm) z) - t n • barPart (fderiv ℝ d.φ z)‖ ∂τ)
      (l : Filter ℕ) (𝓝 0) := by
    refine Tendsto.congr (fun n => ?_) hz
    unfold error
    apply setIntegral_congr_fun d.compact_large.measurableSet
    intro z hzz
    dsimp only
    rw [(d.valid z hzz).2.2]
  obtain ⟨b,hd,hb',hl⟩ := k.affine_compactness d.pos d.z (fun n => f n ∘ d.e.symm)
    d.φ t a l C (fun n => d.smooth_pull (hf n)) (fun z hh => (d.valid z hh).2.1)
    ht ha (fun n => hC _ (hf n).continuous (hb n)) he
  refine ⟨b,?_,hb',h.chart_tendsto d.center d.small d.compact_small
    (d.small_subset.trans d.in_target) (fun n => (hf n).continuous) hb' hl⟩
  intro z hzz
  exact ⟨(hd z hzz).1,(hd z hzz).2.trans
    (congrArg (a • ·) (d.valid z (d.small_subset (ball_subset_closedBall hzz))).2.2)⟩

end PotentialDisk

theorem scalar_limit (u : Finset (PotentialDisk (Y := Y) α))
    (hu : ∀ y : X, ∃ d ∈ u, y ∈ d.inside)
    {f : ℕ → Y.carrier → ℂ} {t : ℕ → ℝ} {l : Ultrafilter ℕ} {a : ℝ}
    (hf : ∀ n, ContMDiff R 𝓘(ℝ,ℂ) ∞ (f n))
    (ht : ∀ n, t n ∈ Ioc (0 : ℝ) 1) (ha : Tendsto t (l : Filter ℕ) (𝓝 a))
    (hb : ∀ n, (∫ y, ‖f n y‖ ∂h.scalarVolume) ≤ 1)
    (hz : ∀ d ∈ u, Tendsto (fun n => d.error (f n) (t n)) (l : Filter ℕ) (𝓝 0)) :
    ∃ b : X → ℂ, Continuous b ∧
      Tendsto (fun n => ∫ y, ‖f n y - b y‖ ∂h.scalarVolume) (l : Filter ℕ) (𝓝 0) ∧
      ∀ y, SolvesAt (Y := Y) α a y b := by
  let _ := h.scalarVolume_locallyFinite
  let _ := h.scalarVolume_openPos
  apply local_limit (SolvesAt (Y := Y) α a) (fun _ _ _ he => SolvesAt.congr he)
    (fun n => (hf n).continuous)
  intro y
  obtain ⟨d,hd,hy⟩ := hu y
  obtain ⟨b,hs,hc,hl⟩ := d.model_limit h hf ht ha hb (hz d hd)
  have hi := d.small_subset.trans d.in_target
  have him : d.inside ⊆ d.e.symm '' d.small := image_mono ball_subset_closedBall
  refine ⟨d.e.symm '' d.small,mem_of_superset (d.open_inside.mem_nhds hy) him,
    d.compact_small.image_of_continuousOn (d.e.symm.continuousOn.mono hi),b ∘ d.e,?_,hl,?_⟩
  · apply hc.comp
    · apply d.e.continuousOn.mono
      rintro _ ⟨z,hz,rfl⟩
      exact d.e.map_target (hi hz)
    · rintro _ ⟨z,hz,rfl⟩
      rwa [d.e.right_inv (hi hz)]
  · obtain ⟨z,hz,rfl⟩ := hy
    have he := hi (ball_subset_closedBall hz)
    have h' := hs z hz
    apply SolvesAt.of_model (p := d.center) (d.e.map_target he)
    · rw [show chartAt E d.center = d.e from rfl,d.e.right_inv he]
      exact h'.1
    · rw [show chartAt E d.center = d.e from rfl,d.e.right_inv he]
      exact h'.2

end NonlinearBKNMorphism.ProjectiveMonodromy

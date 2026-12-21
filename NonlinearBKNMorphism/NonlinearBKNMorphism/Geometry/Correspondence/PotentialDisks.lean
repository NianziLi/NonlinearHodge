import NonlinearBKNMorphism.Analysis.Vanishing.ChartCovector
import NonlinearBKNMorphism.Geometry.Correspondence.AverageDerivatives

/-!
# Compact coordinate disks with a scalar potential

The smaller open disks cover the manifold. The larger compact sets include
a full ball of translations, as needed for the averaging estimates.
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

def HasPotentials (α : X → E →L[ℝ] ℂ) : Prop :=
  ∀ p z, z ∈ (chartAt E p).target → ∃ φ : E → ℂ, ∀ᶠ w in 𝓝 z,
    ContDiffAt ℝ ∞ φ w ∧ barPart (fderiv ℝ φ w) = inParameter α (chartAt E p).symm w

def enlargedDisk {B : Type*} [NormedAddCommGroup B] (z : B) (r : ℝ) :=
  closedBall z r + closedBall 0 r

structure PotentialDisk (α : X → E →L[ℝ] ℂ) where
  center : X
  radius : ℝ
  pos : 0 < radius
  φ : E → ℂ
  valid : ∀ w ∈ enlargedDisk (chartAt E center center) radius,
    w ∈ (chartAt E center).target ∧ ContDiffAt ℝ ∞ φ w ∧
      barPart (fderiv ℝ φ w) = inParameter α (chartAt E center).symm w

variable {α : Y.carrier → Y.model →L[ℝ] ℂ}

namespace PotentialDisk

variable (d : PotentialDisk (Y := Y) α)

abbrev e := chartAt E d.center
abbrev z := d.e d.center
def large := enlargedDisk d.z d.radius
def small := closedBall d.z d.radius
def inside : Set X := d.e.symm '' ball d.z d.radius

theorem compact_large : IsCompact d.large := by
  let _ := FiniteDimensional.proper ℂ E
  exact (isCompact_closedBall _ _).add (isCompact_closedBall _ _)

theorem compact_small : IsCompact d.small := by
  let _ := FiniteDimensional.proper ℂ E
  exact isCompact_closedBall _ _

theorem in_target : d.large ⊆ d.e.target := fun w hw => (d.valid w hw).1

theorem small_subset : d.small ⊆ d.large := by
  intro w hw
  exact ⟨w,hw,0,mem_closedBall_self d.pos.le,add_zero w⟩

theorem open_inside : IsOpen d.inside :=
  d.e.symm.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans (d.small_subset.trans d.in_target))

theorem mem_inside : d.center ∈ d.inside :=
  ⟨d.z,mem_ball_self d.pos,d.e.left_inv (mem_chart_source _ _)⟩

end PotentialDisk

theorem HasPotentials.disk (h : HasPotentials (Y := Y) α) (p : X) :
    ∃ d : PotentialDisk (Y := Y) α, p ∈ d.inside := by
  let e := chartAt E p
  have hm : e p ∈ e.target := e.map_source (mem_chart_source _ _)
  obtain ⟨φ,hφ⟩ := h p (e p) hm
  obtain ⟨r,hr,ha⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((e.open_target.eventually_mem hm).and hφ)
  have he : enlargedDisk (e p) (r/2) ⊆ closedBall (e p) r := by
    rintro _ ⟨a,ha',b,hb,rfl⟩
    rw [mem_closedBall,dist_eq_norm] at ha' hb ⊢
    rw [sub_zero] at hb
    rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans (by linarith)
  let d : PotentialDisk (Y := Y) α :=
    ⟨p,r/2,half_pos hr,φ,fun _ hw => ha (he hw)⟩
  exact ⟨d,d.mem_inside⟩

theorem HasPotentials.cover [CompactSpace Y.carrier] (h : HasPotentials (Y := Y) α) :
    ∃ t : Finset (PotentialDisk (Y := Y) α), ∀ p : X, ∃ d ∈ t, p ∈ d.inside := by
  classical
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover
    (fun d : PotentialDisk (Y := Y) α => d.inside) (fun d => d.open_inside)
    (fun p _ => mem_iUnion.mpr (h.disk p))
  refine ⟨t,fun p => ?_⟩
  obtain ⟨d,hd,hp⟩ := mem_iUnion₂.mp (ht (mem_univ p))
  exact ⟨d,hd,hp⟩

end NonlinearBKNMorphism.ProjectiveMonodromy

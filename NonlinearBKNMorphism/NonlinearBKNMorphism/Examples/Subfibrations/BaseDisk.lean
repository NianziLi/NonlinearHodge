import NonlinearBKNMorphism.Examples.Subfibrations.ProductModel
import NonlinearBKNMorphism.Geometry.Correspondence.HarmonicCharts

/-!
# Centered base charts for a product multisection

A translation of the preferred complex coordinate keeps all of its
constant coordinate vector fields unchanged. Its value at the center
is zero. No uniformity of the sizes of the preferred charts is needed
to construct these centered charts.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subexamples.MultiSection
open Coupling Coupling.Global Sections Graphs Graphs.Hamiltonian TopologicalSpace
open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

attribute [local instance] productBaseSmooth

def baseDisk (s : S) : OpenPartialHomeomorph ℂ S :=
  (Homeomorph.addRight (chartAt ℂ s s)).toOpenPartialHomeomorph.trans (chartAt ℂ s).symm

@[simp]
theorem baseDisk_zero (s : S) : baseDisk s 0 = s := by
  change (chartAt ℂ s).symm (0 + chartAt ℂ s s) = _
  rw [zero_add]
  exact (chartAt ℂ s).left_inv (mem_chart_source ℂ s)

theorem baseDisk_mem (s : S) : (0 : ℂ) ∈ (baseDisk s).source := by
  refine ⟨Set.mem_univ _,?_⟩
  change 0 + chartAt ℂ s s ∈ (chartAt ℂ s).target
  rw [zero_add]
  exact (chartAt ℂ s).map_source (mem_chart_source ℂ s)

variable [IsManifold 𝓘(ℂ,ℂ) 1 S]

theorem baseDisk_forward (s : S) :
    ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (baseDisk s) (baseDisk s).source := by
  have h : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (fun z : ℂ => z + chartAt ℂ s s) :=
    (contDiff_id.add contDiff_const).contMDiff
  exact (contMDiffOn_chart_symm (I := 𝓘(ℝ,ℂ)) (x := s)).comp h.contMDiffOn (fun _ hz => hz.2)

theorem baseDisk_inverse (s : S) :
    ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (baseDisk s).symm (baseDisk s).target := by
  have h : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (fun z : ℂ => z - chartAt ℂ s s) :=
    (contDiff_id.sub contDiff_const).contMDiff
  exact h.comp_contMDiffOn ((contMDiffOn_chart (I := 𝓘(ℝ,ℂ)) (x := s)).mono (fun _ hz => hz.1))

theorem baseDisk_derivative (s : S) (z : ℂ) (hz : z ∈ (baseDisk s).source) (b : ℂ) :
    Global.D ℂ ℂ (baseDisk s) z b = baseAxis s (axisCoord s b) (baseDisk s z) := by
  let e := chartAt ℂ s
  let h := fun t : ℂ => t + e s
  have hmem : h z ∈ e.target := hz.2
  have hd : HasFDerivAt h (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).add_const (e s)
  have hi : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) e.symm (h z) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ,ℂ)) (x := s) (n := ∞)).contMDiffAt
      (e.open_target.mem_nhds hmem)).mdifferentiableAt (by simp)
  have haxis : axisCoord s b = b :=
    DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ,ℂ)) (x := s)) b
  have hh := mfderiv_comp z hi hd.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,hd.fderiv] at hh
  change Global.D ℂ ℂ (e.symm ∘ h) z b = Global.D ℂ ℂ e.symm (e (e.symm (h z))) (axisCoord s b)
  rw [haxis,e.right_inv hmem]
  exact DFunLike.congr_fun hh b

/-- A common choice of disk can be supplied for a normalized atlas.
For arbitrary preferred charts one uses the domain at each point. -/
def CommonBaseDisk (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S]
    (O : Opens ℂ) : Prop :=
  0 ∈ O ∧ ∀ s : S, (O : Set ℂ) ⊆ (baseDisk s).source

def localDisk (s : S) : Opens ℂ := ⟨(baseDisk s).source, (baseDisk s).open_source⟩

end NonlinearBKNMorphism.Subexamples.MultiSection

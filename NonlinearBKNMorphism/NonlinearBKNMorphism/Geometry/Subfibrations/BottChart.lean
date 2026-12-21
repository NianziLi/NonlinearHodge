import NonlinearBKNMorphism.Geometry.Subfibrations.InducedSmooth
import NonlinearBKNMorphism.Geometry.Subfibrations.FamilyProjection
import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothColumns

/-!
Real coordinate matrices of the almost complex structure defined by an
arbitrary Dolbeault operator. The chart is the ordinary smooth chart
centered at the image point, with no compatibility requirement.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Subfibrations

open Linearization Linearization.Curved Graphs
open NzLean.ComplexGeometry.AssociatedBundle

set_option maxHeartbeats 900000

universe u v w z t d
variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)

variable {E : Type d} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {T : Type t} [TopologicalSpace T] [ChartedSpace E T]
    {D : QuotientDbar P}

local notation "IE" => 𝓘(ℝ,E)


local notation "L" => B × V

namespace Bott

section
variable (B V)
omit [FiniteDimensional ℂ B] [FiniteDimensional ℝ V] [IsScalarTower ℝ ℂ B]
  [NormedSpace ℂ B] [T2Space X] [SecondCountableTopology X]

abbrev read (x r : X) := Coupling.Global.D L L (chartAt L x) r
abbrev ret (x r : X) := Coupling.Global.D L L (chartAt L x).symm (chartAt L x r)

theorem read_ret (x r : X) (hr : r ∈ (chartAt L x).source) (v : L) :
    read B V x r (ret B V x r v) = v := by
  let c := chartAt L x
  have he : c ∘ c.symm =ᶠ[𝓝 (c r)] id :=
    (c.open_target.eventually_mem (c.map_source hr)).mono fun _ h => c.right_inv h
  have hd := he.mfderiv_eq (I := IX) (I' := IX)
  have hc : MDifferentiableAt IX IX c (c.symm (c r)) :=
    (mdifferentiable_chart _).mdifferentiableAt (c.map_target (c.map_source hr))
  have hi : MDifferentiableAt IX IX c.symm (c r) :=
    (mdifferentiable_chart _).symm.mdifferentiableAt (c.map_source hr)
  rw [mfderiv_comp _ hc hi,mfderiv_id] at hd
  change (Coupling.Global.D L L c (c.symm (c r))).comp (ret B V x r) =
    ContinuousLinearMap.id ℝ (L) at hd
  rw [c.left_inv hr] at hd
  exact DFunLike.congr_fun hd v

theorem ret_read (x r : X) (hr : r ∈ (chartAt L x).source) (v : RealT B V r) :
    ret B V x r (read B V x r v) = v := by
  let c := chartAt L x
  have he : c.symm ∘ c =ᶠ[𝓝 r] id :=
    (c.open_source.eventually_mem hr).mono fun _ h => c.left_inv h
  have hd := he.mfderiv_eq (I := IX) (I' := IX)
  rw [mfderiv_comp _ ((mdifferentiable_chart _).symm.mdifferentiableAt (c.map_source hr))
    ((mdifferentiable_chart _).mdifferentiableAt hr),mfderiv_id] at hd
  exact DFunLike.congr_fun hd v
end

variable (D)

/-- Matrix of the ambient complex structure in the chart centered at x. -/
def Jmatrix (x : X) (z : L) : (L) →L[ℝ] (L) :=
  let _ : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  let r := (chartAt L x).symm z
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := L) (F' := L)
    ((read B V x r).toLinearMap.comp
      ((Sections.inducedJ P D r).comp (ret B V x r).toLinearMap))

theorem Jmatrix_read (x r : X) (hr : r ∈ (chartAt L x).source) (v : RealT B V r) :
    Jmatrix D x (chartAt L x r) (read B V x r v) =
      read B V x r ((dolbeaultJ P D).J r v) := by
  let q := (chartAt L x).symm (chartAt L x r)
  change read B V x q (Sections.inducedJ P D q (ret B V x q (read B V x r v))) = _
  unfold q
  rw [(chartAt L x).left_inv hr,ret_read _ _ _ _ hr]
  rfl

theorem Jmatrix_sq (x : X) (v : L) :
    Jmatrix D x (chartAt L x x) (Jmatrix D x (chartAt L x x) v) = -v := by
  have h := mem_chart_source L x
  obtain ⟨w,rfl⟩ : ∃ w, read B V x x w = v := ⟨_,read_ret _ _ x x h v⟩
  exact (congrArg (Jmatrix D x (chartAt L x x)) (Jmatrix_read D x x h w)).trans
    ((Jmatrix_read D x x h _).trans
      ((congrArg (read B V x x) ((dolbeaultJ P D).square x w)).trans
        (map_neg (read B V x x) w)))

theorem Jmatrix_smooth (x : X) :
    ContDiffAt ℝ ∞ (Jmatrix D x) (chartAt L x x) := by
  let _ : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  apply NonlinearHodge.PaperGeometry.MultiComplexRegularity.contDiffAt_clm_of_apply
  intro v
  let c := chartAt L x
  have hx : x ∈ c.source := mem_chart_source L x
  have h : SmoothTangentAt B V (fun r : X => ret B V x r v) x := by
    refine (contMDiffAt_const (c := v)).congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.eventually_mem hx] with r hr
    exact read_ret _ _ x r hr v
  have h' := induced_smooth D h
  have hc : ContMDiffAt IX IX ∞ c.symm (c x) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hx))
  unfold SmoothTangentAt at h'
  exact contMDiffAt_iff_contDiffAt.mp (h'.comp_of_eq hc (c.left_inv hx))

end Bott
end NonlinearBKNMorphism.Subfibrations

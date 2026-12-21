import NonlinearBKNMorphism.Examples.Sections.HorizontalArea
import NonlinearBKNMorphism.Cohomology.Sections.ContinuousDegree
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Horizontal restriction on the elliptic product

For the section of constant second coordinate z, the full form pulls
back to the standard area. Orthogonality to the vertical vectors
reduces its horizontal part by a factor depending on z.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.Square.HorizontalExample

open Complex Filter Topology Set Sections Bochner Graphs Graphs.Hamiltonian
open Coupling Coupling.Global Subfibrations
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open scoped Manifold ContDiff

local notation "R" => 𝓘(ℝ,ℂ)
local notation "J" => 𝓘(ℂ,ℂ)
local notation "X" => (Torus × Torus)
local notation "E" => (ℂ × ℂ)
local notation "RX" => 𝓘(ℝ,E)
local notation "CX" => 𝓘(ℂ,E)
local notation "P" => Shear.ellipticBundle

set_option maxHeartbeats 1000000


local instance : CompactSpace Torus := compact

def slice (z : Torus) : SmoothSection ℂ ℂ (P).f where
  map s := (s,z)
  right _ := rfl
  smooth := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk contMDiff_const

theorem holomorphic (z : Torus) : ContMDiff J CX ∞ (slice z).map := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_id.prodMk contMDiff_const

theorem slice_du (z s : Torus) (v : ℂ) : du (slice z) s v = (v,0) := by
  have h := mfderiv_prodMk (mdifferentiableAt_id (I := R) (x := s))
    (mdifferentiableAt_const (I := R) (I' := R) (c := z))
  rw [mfderiv_id, mfderiv_const] at h
  change mfderiv R RX (slice z).map s v = _
  rw [modelWithCornersSelf_prod]
  exact DFunLike.congr_fun h v

def tensor (ρ : Torus → ℝ) (x : X) : RealT ℂ ℂ x →ₗ[ℝ] RealT ℂ ℂ x →ₗ[ℝ] ℝ :=
  bilinear (val (omega ρ) x)

theorem full (ρ : Torus → ℝ) (z s : Torus) (v w : ℂ) :
    sectionForm (slice z) (tensor ρ) s v w = area v w := by
  change val (omega ρ) (s,z) ![du (slice z) s v, du (slice z) s w] = _
  rw [slice_du, slice_du, omega_eval]
  simp [area]

theorem exists_lift {ρ : Torus → ℝ} (hρ : ContMDiff R 𝓘(ℝ,ℝ) ∞ ρ) (hpos : ∀ z, 0 < ρ z) :
    ∃ (g : FiberwiseKahlerMetric P) (H : RealConnection ℂ ℂ (P).f),
      Induces g H (tensor ρ) ∧ PreservesFiberForm g H := by
  obtain ⟨hs,hc⟩ := omega_regular hρ
  have hp := omega_positive hρ hpos
  let g := RestrictedMetric.fiberMetric P (omega ρ) hs hc
    (fun x v w => hp.2.1 x v.val w.val)
    (fun x v hv => hp.2.2 ⟨x,v.val⟩ (fun he => hv (Subtype.ext he)))
  have hr : SymplecticLift.Restricts g (omega ρ) := fun _ _ _ => rfl
  obtain ⟨H,hH,_⟩ := SymplecticLift.induced hs hr
  exact ⟨g,H,hH,RestrictedMetric.preserves_of_closed P (omega ρ) hs hc hH⟩

private theorem area_add_left (u v w : ℂ) : area (u+v) w = area u w + area v w := by
  simp [area]
  ring

private theorem area_add_right (u v w : ℂ) : area u (v+w) = area u v + area u w := by
  simp [area]
  ring

theorem horizontal {ρ : Torus → ℝ} (hpos : ∀ z, 0 < ρ z)
    {g : FiberwiseKahlerMetric P} {H : RealConnection ℂ ℂ (P).f}
    (hi : Induces g H (tensor ρ)) (z s : Torus) (v w : ℂ) :
    horizontalForm (slice z) H (tensor ρ) s v w = ρ z / (1 + ρ z) * area v w := by
  let x := (s,z)
  let a : E := H.lift x v
  let b : E := H.lift x w
  have ha : a.1 = v := (Shear.projection x a).symm.trans (H.right x v)
  have hb : b.1 = w := (Shear.projection x b).symm.trans (H.right x w)
  have ho (u : ℂ) : area (v+a.2) u + ρ z * area a.2 u = 0 := by
    have h := hi.orthogonal x v ⟨(0,u),Shear.projection x (0,u)⟩
    change val (omega ρ) (s,z) ![a,(0,u)] = 0 at h
    rw [omega_eval] at h
    simpa only [ha,zero_add] using h
  change val (omega ρ) (s,z) ![a,b] = _
  rw [omega_eval, ha, hb, area_add_right, add_assoc, ho, add_zero]
  have h := ho w
  rw [area_add_left] at h ⊢
  have hn : 0 < 1 + ρ z := by linarith [hpos z]
  field_simp
  linear_combination h

/-- The homotopy stays inside the family of constant holomorphic sections. -/
theorem through_slices (z : Torus) :
    ∃ F : ContinuousMap.Homotopy ⟨(slice 0).map,(slice 0).smooth.continuous⟩
        ⟨(slice z).map,(slice z).smooth.continuous⟩,
      ∀ t, ∃ y : Torus, (fun s => F (t,s)) = (slice y).map := by
  obtain ⟨a,rfl⟩ := covering.surjective z
  let p : unitInterval → Torus := fun t => Square.π ((t:ℝ) • a)
  have hp : Continuous p := covering.continuous.comp (continuous_subtype_val.smul continuous_const)
  refine ⟨{ toFun := fun w => (w.2, p w.1)
            continuous_toFun := continuous_snd.prodMk (hp.comp continuous_fst)
            map_zero_left := ?_
            map_one_left := ?_ },fun t => ⟨p t,rfl⟩⟩
  · intro s
    change (s,p 0) = (s,0)
    simp [p]
  · intro s
    change (s,p 1) = (s,Square.π a)
    simp [p]

private theorem distinct : ∃ z : Torus, z ≠ 0 := by
  let e := chartAt ℂ (0:Torus)
  have h₀ : e 0 ∈ e.target := e.map_source (mem_chart_source _ _)
  have h : ∀ᶠ z in 𝓝[≠] (e 0), z ∈ e.target :=
    (eventually_mem_set.mpr (e.open_target.mem_nhds h₀)).filter_mono nhdsWithin_le_nhds
  obtain ⟨z,hz,hn⟩ := (h.and (eventually_mem_nhdsWithin)).exists
  exact ⟨e.symm z, fun he => hn ((e.right_inv hz).symm.trans (congrArg e he))⟩

theorem density : ∃ (ρ : Torus → ℝ) (z : Torus),
    ContMDiff R 𝓘(ℝ,ℝ) ∞ ρ ∧ (∀ y, 0 < ρ y) ∧ ρ 0 = 1 ∧ ρ z = 2 := by
  obtain ⟨z,hz⟩ := distinct
  obtain ⟨χ,h₀,h₁,hr⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed R (n := ⊤)
    (isClosed_singleton (x := (0:Torus))) (isClosed_singleton (x := z)) (by simpa using hz.symm)
  refine ⟨fun y => 1 + χ y, z, contMDiff_const.add χ.contMDiff, fun y =>
    add_pos_of_pos_of_nonneg one_pos (hr y).1, ?_, ?_⟩
  · simp only [h₀.self_of_nhdsSet 0 rfl,add_zero]
  · simp only [h₁.self_of_nhdsSet z rfl]
    norm_num


end NonlinearBKNMorphism.Examples.Square.HorizontalExample

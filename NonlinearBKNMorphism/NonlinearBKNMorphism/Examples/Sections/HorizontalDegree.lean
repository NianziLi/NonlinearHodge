import NonlinearBKNMorphism.Examples.Sections.HorizontalSections
import NonlinearBKNMorphism.Cohomology.Sections.ClosedPowerOfClosed

/-!
# Remark 3.6. Homotopic sections of different horizontal degrees

The base and total space are compact Kähler manifolds. Along the
homotopy every section is holomorphic. The horizontal degrees at the
endpoints are one half and two thirds of the base area.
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

open MeasureTheory
local instance : CompactSpace Torus := compact

local notation "n₀" => Module.finrank ℂ ℂ
local notation "μ₀" => MetricTensor.volume (baseMetric base base_positive) (Module.finBasis ℝ ℂ) (n₀)
local notation "fr" => unitaryFrame base base_positive

/-- The projection has the product complex structure. -/
theorem product_kahler_base :
    CompactSpace Torus ∧ CompactSpace X ∧ IsManifold CX 1 X ∧
    ContMDiff CX J ∞ (P).f ∧ ClosedTwo base ∧ ClosedPowerOn base (n₀ - 1) := by
  refine ⟨compact,inferInstance,?_,?_,base_regular.2,
    closedPowerOn_of_closed base_regular.1 base_regular.2 _⟩
  · rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := J) (I' := J) (n := 1) Torus Torus
  · rw [modelWithCornersSelf_prod]
    exact contMDiff_fst

def baseVolume : ℝ := (μ₀).real univ

theorem baseVolume_pos : 0 < baseVolume := by
  let : IsLocallyFiniteMeasure (μ₀) := MetricTensor.locallyFinite _ _ _
  let : (μ₀).IsOpenPosMeasure := MetricTensor.openPos _ _ _
  exact measureReal_univ_pos (μ := μ₀)

theorem degree_area (a : ℝ) :
    wedgeDegree base base_positive (fun _ v w => a * area v w) = baseVolume * a := by
  rw [wedgeDegree_eq_degree base_positive (by simp)]
  have ev (s : Torus) (i : Fin (n₀)) : area ((fr) s i) (I • (fr) s i) = 1 := by
    have h := unitaryFrame_spec base base_positive s (Sum.inl i) (Sum.inl i)
    rw [ite_eq_left rfl] at h
    rw [← areaForm_apply]
    exact h
  have h (s : Torus) :
      contraction ((fr) s) (fun v w => a * area v w) / (n₀ : ℝ) = a := by
    unfold contraction
    simp only [ev, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp
  unfold degree
  simp_rw [h]
  rw [integral_const,smul_eq_mul]
  rfl

theorem degree_horizontal {ρ : Torus → ℝ} (hpos : ∀ z, 0 < ρ z)
    {g : FiberwiseKahlerMetric P} {H : RealConnection ℂ ℂ (P).f}
    (hi : Induces g H (tensor ρ)) (z : Torus) :
    wedgeDegree base base_positive (horizontalForm (slice z) H (tensor ρ)) =
      baseVolume * (ρ z / (1 + ρ z)) := by
  rw [show horizontalForm (slice z) H (tensor ρ) = _ from
    funext (fun s => funext (fun v => funext (horizontal hpos hi z s v)))]
  exact degree_area _

def form (Ω : Subfibrations.TwoForm E X) (x : X) :
    RealT ℂ ℂ x →ₗ[ℝ] RealT ℂ ℂ x →ₗ[ℝ] ℝ :=
  bilinear (val Ω x)

/-- The same closed positive form induces the connection used for both
horizontal degrees. The full degrees agree by Lemma 3.5. -/
theorem remark36 :
    ∃ (Ω : Subfibrations.TwoForm E X) (g : FiberwiseKahlerMetric P)
      (H : RealConnection ℂ ℂ (P).f) (u v : SmoothSection ℂ ℂ (P).f),
      Subfibrations.Hermitian (baseComplex E X) Ω ∧ ClosedTwo Ω ∧
      Induces g H (form Ω) ∧ PreservesFiberForm g H ∧
      ContMDiff J CX ∞ u.map ∧ ContMDiff J CX ∞ v.map ∧
      ContinuousMap.Homotopic ⟨u.map,u.smooth.continuous⟩ ⟨v.map,v.smooth.continuous⟩ ∧
      (∃ F : ContinuousMap.Homotopy ⟨u.map,u.smooth.continuous⟩ ⟨v.map,v.smooth.continuous⟩,
        ∀ t, ∃ w : SmoothSection ℂ ℂ (P).f, ContMDiff J CX ∞ w.map ∧
          (fun s => F (t,s)) = w.map) ∧
      sectionForm u (form Ω) = sectionForm v (form Ω) ∧
      wedgeDegree base base_positive (sectionForm u (form Ω)) =
        wedgeDegree base base_positive (sectionForm v (form Ω)) ∧
      wedgeDegree base base_positive (horizontalForm u H (form Ω)) = baseVolume / 2 ∧
      wedgeDegree base base_positive (horizontalForm v H (form Ω)) = 2 * baseVolume / 3 ∧
      wedgeDegree base base_positive (horizontalForm u H (form Ω)) <
        wedgeDegree base base_positive (horizontalForm v H (form Ω)) := by
  obtain ⟨ρ,z,hρ,hpos,h₀,h₁⟩ := density
  obtain ⟨g,H,hi,hp⟩ := exists_lift hρ hpos
  obtain ⟨F,hF⟩ := through_slices z
  have a : wedgeDegree base base_positive (horizontalForm (slice 0) H (tensor ρ)) =
      baseVolume / 2 := by
    rw [degree_horizontal hpos hi, h₀]
    ring
  have b : wedgeDegree base base_positive (horizontalForm (slice z) H (tensor ρ)) =
      2 * baseVolume / 3 := by
    rw [degree_horizontal hpos hi, h₁]
    ring
  refine ⟨omega ρ,g,H,slice 0,slice z,omega_positive hρ hpos,(omega_regular hρ).2,hi,hp,
    holomorphic _,holomorphic _,⟨F⟩,⟨F,?_⟩,?_,?_,a,b,?_⟩
  · intro t
    obtain ⟨y,hy⟩ := hF t
    exact ⟨slice y,holomorphic _,hy⟩
  · funext s v w
    exact (full ρ 0 s v w).trans (full ρ z s v w).symm
  · exact section_degree_continuous_homotopy («P» := P) (slice 0) (omega ρ) base base_positive
      (by simp) (closedPowerOn_of_closed base_regular.1 base_regular.2 _) (slice z)
      (omega_regular hρ).1 (omega_regular hρ).2 ⟨F⟩
  · have h : baseVolume / 2 < 2 * baseVolume / 3 := by linarith [baseVolume_pos]
    exact a.trans_lt (h.trans_eq b.symm)

end NonlinearBKNMorphism.Examples.Square.HorizontalExample

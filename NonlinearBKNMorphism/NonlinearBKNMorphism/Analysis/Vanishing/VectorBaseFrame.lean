import NonlinearBKNMorphism.Geometry.Correspondence.ChartVelocity
import NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume
import NonlinearBKNMorphism.Geometry.HarmonicMetric.UnitaryGauge
import NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm

/-!
# Smooth orthonormal bases in Hermitian coordinates

Pull the tangent metric back to the domain of the inverse coordinate
map. Smoothness of the fundamental form gives smoothness of the Gram
coefficients. The positive metric then gives a family of orthonormal
bases, with smooth coordinates throughout this chart.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector

open Filter Topology Complex Bochner Coupling.Global
open scoped ContDiff Manifold
open private tangentHermitian from NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume

variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [TopologicalSpace S] [ChartedSpace E S] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) 1 S]
    (Ω : Subfibrations.TwoForm E S) (hΩ : Subfibrations.Hermitian (baseComplex E S) Ω)

namespace Tangent

local instance tangentSmooth : IsManifold 𝓘(ℝ,E) ∞ S := Graphs.realBaseSmooth E S
local instance tangentFinite : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E

local notation "baseC" => chartAt E
local notation "N" => Module.finrank ℂ E

variable (p : S)

def metric (x a b : E) : ℂ :=
  (plot Ω (baseC p).symm x ![a,I • b] : ℂ) + (plot Ω (baseC p).symm x ![a,b] : ℂ) * I

include hΩ in
theorem smooth (a b : E) : ContDiffOn ℝ ∞ (fun x => metric Ω p x a b) (baseC p).target := by
  intro x hx
  have h := (regularity_plot hΩ.1 (baseC p).open_target (p := (baseC p).symm)
    contMDiffOn_chart_symm).1.contDiffAt ((baseC p).open_target.mem_nhds hx)
  have hs (v : E) : ContDiffAt ℝ ∞ (fun y => (plot Ω (baseC p).symm y ![a,v] : ℂ)) x :=
    ofRealCLM.contDiff.contDiffAt.comp x
      ((ContinuousAlternatingMap.apply ℝ E ℝ ![a,v]).contDiff.contDiffAt.comp x h)
  exact ((hs (I • b)).add ((hs b).mul (contDiffAt_const (c := I)))).contDiffWithinAt

include hΩ in
theorem positive (x : E) (hx : x ∈ (baseC p).target) :
    ∃ H : Graphs.Hermitian E (ContinuousLinearMap.lsmul ℝ ℂ (E := E) I).toLinearMap,
      ∀ a b, H.form a b = metric Ω p x a b := by
  let G := tangentHermitian Ω hΩ ((baseC p).symm x)
  let L := D E E (baseC p).symm x
  have hL (v : E) : L (I • v) = I • L v := by
    have hc := (contMDiffOn_chart_symm (I := 𝓘(ℂ,E)) (n := 1) (x := p)).contMDiffAt
      ((baseC p).open_target.mem_nhds hx)
    have hr := (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (n := ∞) (x := p)).contMDiffAt
      ((baseC p).open_target.mem_nhds hx)
    exact Subfibrations.complexJ_mfderiv (hc.mdifferentiableAt one_ne_zero)
      (hr.mdifferentiableAt (by simp)) v
  have hn (v : E) (hv : v ≠ 0) : L v ≠ 0 := by
    have he := Graphs.Hamiltonian.chart_inverse (baseC p) _ ((baseC p).map_target hx)
      contMDiffOn_chart contMDiffOn_chart_symm v
    rw [(baseC p).right_inv hx] at he
    intro h
    change D E E (baseC p) ((baseC p).symm x) (L v) = v at he
    rw [h,map_zero] at he
    exact hv he.symm
  refine ⟨{ form := G.form.compl₁₂ L.toLinearMap L.toLinearMap
            linear_I := ?_
            symm := fun a b => G.symm (L a) (L b)
            pos := fun a ha => G.pos _ (hn a ha) }, ?_⟩
  · intro a b
    change G.form (L a) (L (I • b)) = I * G.form (L a) (L b)
    rw [hL]
    exact G.linear_I _ _
  intro a b
  rw [metric,plot_eval,plot_eval]
  change G.form (L a) (L b) = (val Ω ((baseC p).symm x) ![L a,L (I • b)] : ℂ) +
    (val Ω ((baseC p).symm x) ![L a,L b] : ℂ) * I
  rw [hL]
  rfl

/-- Smooth orthonormal frames for the metric represented in local
coordinates, including the empty basis of the zero-dimensional chart. -/
structure Frame where
  basis : E → Module.Basis (Fin (N)) ℂ E
  unitary : ∀ x ∈ (baseC p).target, ∀ i j, metric Ω p x (basis x i) (basis x j) =
    if i = j then 1 else 0
  regular : ∀ x ∈ (baseC p).target, ∀ i, ContDiffAt ℝ ∞ (fun y => basis y i) x

include hΩ in
theorem exists_frame : Nonempty (Frame Ω p) := by
  obtain ⟨L,hL,-,hs⟩ := HarmonicMetric.exists_unitaryGauge (baseC p).open_target
    (metric Ω p) (positive Ω hΩ p) (smooth Ω hΩ p)
  let b := stdOrthonormalBasis ℂ E
  refine ⟨⟨fun x => b.toBasis.map (L x).symm,?_,?_⟩⟩
  · intro x hx i j
    change metric Ω p x ((L x).symm (b i)) ((L x).symm (b j)) = _
    rw [← hL x hx, (L x).apply_symm_apply, (L x).apply_symm_apply]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  intro x hx i
  exact (hs (x,b i) hx).comp x (contDiffAt_id.prodMk (contDiffAt_const (c := b i)))

def orthonormal : Frame Ω p := Classical.choice (exists_frame Ω hΩ p)

end Tangent

end NonlinearBKNMorphism.Vanishing.Vector

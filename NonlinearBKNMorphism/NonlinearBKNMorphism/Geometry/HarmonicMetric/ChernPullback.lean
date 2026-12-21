import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalRicci

/-!
# Pulling a Hermitian holomorphic line back along a holomorphic map

The frames are indexed by points of the source. Their holomorphic
transition functions and Hermitian lengths are ordinary compositions.
The local Levi formula makes the pullback identity for the Chern
form an equality of forms before passing to cohomology.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.Line

open Coupling.Global Subfibrations Filter
open scoped Manifold ContDiff Topology

variable {A M B S : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A]
    [IsScalarTower ℝ ℂ A] [FiniteDimensional ℂ A]
    [TopologicalSpace M] [ChartedSpace A M] [IsManifold 𝓘(ℂ,A) 1 M]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]

local notation "RA" => 𝓘(ℝ,A)
local notation "RB" => 𝓘(ℝ,B)

variable (f : S → M) (hf : MDifferentiable 𝓘(ℂ,B) 𝓘(ℂ,A) f)

include hf in
theorem Regular.pullback {g : M → ℂ} {s : S} (h : Regular (B := A) g (f s)) :
    Regular (B := B) (g ∘ f) s := by
  have hs := smooth_of_complex (holomorphic_smooth hf) s
  have hd := hs.mdifferentiableAt (by simp)
  have eq (v : B) : D B ℂ (g ∘ f) s v = D A ℂ g (f s) (D B A f s v) :=
    DFunLike.congr_fun (mfderiv_comp s (h.1.mdifferentiableAt (by simp)) hd) v
  have rot (v : B) : D B A f s (Complex.I • v) = Complex.I • D B A f s v :=
    complexJ_mfderiv (hf s) hd v
  refine ⟨h.1.comp s hs,?_⟩
  intro v
  rw [eq,eq,rot,h.2]

namespace Atlas

variable (L : Atlas A M)

/-- The frame at s is the pullback of the frame at f s. -/
def pullback : Atlas B S where
  U i := f ⁻¹' L.U (f i)
  opened i := (L.opened (f i)).preimage hf.continuous
  center i := L.center (f i)
  g i j := L.g (f i) (f j) ∘ f
  reg i j s hi hj := Regular.pullback f hf (L.reg (f i) (f j) (f s) hi hj)
  diag i s hi := L.diag (f i) (f s) hi
  cocycle i j k s hi hj hk := L.cocycle (f i) (f j) (f k) (f s) hi hj hk
  h i := L.h (f i) ∘ f
  pos i s hi := L.pos (f i) (f s) hi
  smooth i s hi := (L.smooth (f i) (f s) hi).comp s (smooth_of_complex (holomorphic_smooth hf) s)
  metric i j s hi hj := L.metric (f i) (f j) (f s) hi hj

theorem c₁_pullback : (pullback f hf L).c₁ = pullTwo B f L.c₁ := by
  let _ := complexAtlasSmooth B S
  let _ := realAtlasOfComplex B S
  let _ := complexAtlasSmooth A M
  let _ := realAtlasOfComplex A M
  funext s
  let c := chartAt A (f s)
  let K := pullback f hf L
  have hc : f s ∈ c.source := mem_chart_source _ _
  have h : K.logWeight s =ᶠ[𝓝 s] L.weightChart (f s) (f s) ∘ (c ∘ f) := by
    filter_upwards [hf.continuous.continuousAt.eventually (c.open_source.eventually_mem hc)]
      with y hy
    change L.logWeight (f s) (f y) = L.logWeight (f s) (c.symm (c (f y)))
    rw [c.left_inv hy]
  have hs := holomorphic_smooth hf s
  have hd := smoothAt_of_complex hs
  have ht : ContMDiffAt 𝓘(ℂ,A) 𝓘(ℂ,A) ∞ c (f s) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hc)
  have hr := smoothAt_of_complex ht
  have hu : c.symm (c (f s)) ∈ L.U (f s) := by rw [c.left_inv hc]; exact L.center _
  have hh := ddc_local h (L.chart_log (f s) (c.map_source hc) hu)
    (ht.comp s hs) (hr.comp s hd)
  have de (v : B) : D B A (c ∘ f) s v = D B A f s v :=
    (DFunLike.congr_fun (mfderiv_comp s (hr.mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp))) v).trans (chart_center (B := A) (f s) (D B A f s v))
  change val K.c₁ s = val (pullTwo B f L.c₁) s
  apply two_ext
  intro v w
  rw [val_pull]
  refine (K.c₁_eq_ddc (K.center s) v w).trans ?_
  change -(4 * Real.pi)⁻¹ * (show B [⋀^Fin 2]→L[ℝ] ℝ from
    ddc B (K.logWeight s) s) ![v,w] = _
  rw [hh,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change -(4 * Real.pi)⁻¹ * levi (L.weightChart (f s) (f s)) (c (f s))
    (fun i => D B A (c ∘ f) s (![v,w] i)) = _
  simp_rw [de]
  have he : (fun i => D B A f s (![v,w] i)) = ![D B A f s v,D B A f s w] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  rfl

end Atlas
end NonlinearBKNMorphism.Bochner.Line

import NonlinearBKNMorphism.Analysis.ChernLu.NativeHorizontal
import NonlinearBKNMorphism.Analysis.ChernLu.WindowGeometry

/-!
# Energy in the original vertical metric

The section energy used in the estimates is the squared norm of
the intrinsic difference of the section derivative and horizontal lift.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.HomChart

open Complex Filter Vanishing.Vector Bochner
open _root_.NonlinearBKNMorphism.ChernLu.Normal
open scoped ContDiff Topology Manifold

universe u
set_option maxHeartbeats 400000

variable {E W V M X : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) 1 M]
    [TopologicalSpace X] [ChartedSpace W X]
    {f : X → M} {s : M → X}

local notation "IE" => 𝓘(ℂ,E)
local notation "IW" => 𝓘(ℂ,W)
local notation "center" => (fun p : M => chartAt E p p)

def relative (s : M → X) (H : X → E →L[ℂ] W) (p : M) (v : E) : W :=
  let w : W := mfderiv IE IW s p v
  w - H (s p) v

variable (Ω : Subfibrations.TwoForm E M) (hΩ : Subfibrations.Hermitian (baseComplex E M) Ω)

def sectionEnergy (m : VerticalMetric E W f) (H : X → E →L[ℂ] W) (s : M → X) (p : M) : ℝ :=
  ∑ j, let a := relative s H p (unitaryFrame Ω hΩ p j)
       (evaluate m (s p) a a).re

theorem restrict_energy (U : Windows M) (m : VerticalMetric E W f)
    (H : X → E →L[ℂ] W) (hs : MDifferentiable IE IW s) :
    let ε := evaluate m
    let d := sectionEnergy Ω hΩ m H s
    let Ω₁ := U.form E Ω
    let h₁ := U.hermitian E hΩ
    let M₁ := U.manifold E
    letI := U.charts E
    letI : IsManifold 𝓘(ℂ,E) 1 M := M₁
    ∀ n : VerticalMetric E W f, evaluate n = ε → sectionEnergy Ω₁ h₁ n H s = d := by
  have hd := restrict_deriv U hs
  have he : let R := relative s H
            letI := U.charts E
            relative s H = R := by
    funext p v
    exact congrArg (fun w => w - H (s p) v) (congrFun (congrFun hd p) v)
  intro _ _ _ _ _ n hn
  unfold sectionEnergy
  rw [he,hn]
  rfl

namespace Slices

variable (C : Slices E W V f s) (m : VerticalMetric E W f)
    (hf : MDifferentiable 𝓘(ℂ,W) 𝓘(ℂ,E) f) (hs : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,W) s)
    (hr : Function.RightInverse s f) (H : X → E →L[ℂ] W)
    (hm : C.SmoothMetric m) (hH : C.SmoothLift H) (hL : Split f H)

include hf hs hr hL in
theorem read_relative (p : M) (v : E) :
    C.along p (C.graph p (center p))
        (fderiv ℂ (C.φ p) (center p) v - C.coeff H p (C.graph p (center p)) v) =
      relative s H p v := by
  have hp := mem_chart_source E p
  have ht := C.image p p hp
  have he : C.graph p (center p) = C.e p (s p) := by
    rw [C.graph_eq hr p ((chartAt E p).map_source hp),(chartAt E p).left_inv hp]
  have hh := C.read_lift hf hL ht v
  rw [hr p,back_center] at hh
  let w : W := mfderiv IE IW s p v
  have ha : C.forward p (s p) w = (v,fderiv ℂ (C.φ p) (center p) v) := C.read_section hs hr p v
  have hd := map_sub (C.forward p (s p)) w (H (s p) v)
  rw [ha,hh,Prod.mk_sub_mk,sub_self] at hd
  rw [he,← C.left ht (relative s H p v)]
  exact congrArg (C.backward p (C.e p (s p))) hd.symm

include hL in
theorem energy_eq (p : M) :
    (C.graphData m H hf hs hr hm hH).energy Ω hΩ p = sectionEnergy Ω hΩ m H s p := by
  have hp := mem_chart_source E p
  have he : (C.e p).symm (C.graph p (center p)) = s p := by
    rw [C.graph_inv hr p ((chartAt E p).map_source hp),(chartAt E p).left_inv hp]
  unfold Graph.energy Graph.size sectionEnergy
  apply Finset.sum_congr rfl
  intro j _
  let v := unitaryFrame Ω hΩ p j
  let a := fderiv ℂ (C.φ p) (center p) v - C.coeff H p (C.graph p (center p)) v
  change (C.pair m p (C.graph p (center p)) a a).re = _
  unfold pair
  rw [he, show C.along p (C.graph p (center p)) a = relative s H p v from
    C.read_relative hf hs hr H hL p v]

end Slices
end NonlinearBKNMorphism.ChernLu.HomChart

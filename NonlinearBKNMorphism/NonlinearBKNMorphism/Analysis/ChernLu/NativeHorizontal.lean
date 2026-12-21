import NonlinearBKNMorphism.Analysis.ChernLu.GraphFormula
import NonlinearBKNMorphism.Analysis.ChernLu.NativeMetric

/-!
# Horizontal sections in intrinsic tangent spaces

Identify the coordinate equality dφ = H with equality of the actual
section differential and the horizontal splitting. The adapted chart
at the centre does not have to preserve the metric.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.HomChart.Slices

open Complex Filter Bochner MeasureTheory _root_.NonlinearBKNMorphism.ChernLu.Normal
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
    (C : Slices E W V f s) (m : VerticalMetric E W f)
    (hf : MDifferentiable 𝓘(ℂ,W) 𝓘(ℂ,E) f) (hs : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,W) s)
    (hr : Function.RightInverse s f) (H : X → E →L[ℂ] W)
    (hm : C.SmoothMetric m) (hH : C.SmoothLift H) (hL : Split f H)

local notation "IE" => 𝓘(ℂ,E)
local notation "IW" => 𝓘(ℂ,W)
local notation "IT" => 𝓘(ℂ,E × V)
local notation "center" => (fun p : M => chartAt E p p)

omit [FiniteDimensional ℂ E] in
theorem back_center (p : M) (v : E) : backD p (center p) v = v := by
  have h := backD_chart p p (mem_chart_source E p) v
  rwa [chartD_center] at h

include hs hr in
theorem read_section (p : M) (v : E) :
    C.forward p (s p) (mfderiv IE IW s p v) = (v,fderiv ℂ (C.φ p) (center p) v) := by
  let a := chartAt E p
  have hp : p ∈ a.source := mem_chart_source E p
  have hx := a.map_source hp
  have hz : s (a.symm (a p)) ∈ (C.e p).source := C.image p _ (a.map_target hx)
  have he : C.e p ∘ s ∘ a.symm =ᶠ[𝓝 (a p)] C.graph p :=
    (in_target p).mono fun _ hy => (C.graph_eq hr p hy).symm
  have hu : DifferentiableAt ℂ (C.φ p) (a p) :=
    ((C.φ_hol hs p).contDiffAt (a.open_target.mem_nhds hx)).differentiableAt (by simp)
  have hg : fderiv ℂ (C.graph p) (a p) =
      (ContinuousLinearMap.id ℂ E).prod (fderiv ℂ (C.φ p) (a p)) :=
    ((hasFDerivAt_id (𝕜 := ℂ) (a p)).prodMk hu.hasFDerivAt).fderiv
  have hh := he.mfderiv_eq (I := IE) (I' := IT)
  have hsh : MDifferentiableAt IE IW (s ∘ a.symm) (a p) := (hs _).comp _ (symm_hol p hx)
  rw [mfderiv_comp (a p) ((C.hol p).mdifferentiableAt hz) hsh,
      mfderiv_comp (a p) (hs _) (symm_hol p hx),
      mfderiv_eq_fderiv,hg] at hh
  have ht : C.forward p (s (a.symm (a p)))
      (mfderiv IE IW s (a.symm (a p)) (backD p (a p) v)) =
      (v,fderiv ℂ (C.φ p) (a p) v) := DFunLike.congr_fun hh v
  rw [a.left_inv hp,back_center] at ht
  exact ht

local notation "G" => C.graphData m H hf hs hr hm hH

include hL in
theorem horizontal_iff (p : M) :
    (G).Horizontal p ↔ ∀ v : E, mfderiv IE IW s p v = H (s p) v := by
  have hp := mem_chart_source E p
  have ht := C.image p p hp
  have he : C.graph p (center p) = C.e p (s p) := by
    rw [C.graph_eq hr p ((chartAt E p).map_source hp),(chartAt E p).left_inv hp]
  have hh (v : E) : C.forward p (s p) (H (s p) v) =
      (v,C.coeff H p (C.graph p (center p)) v) := by
    have h := C.read_lift hf hL ht v
    rw [hr p,back_center,← he] at h
    exact h
  change fderiv ℂ (C.φ p) (center p) = C.coeff H p (C.graph p (center p)) ↔ _
  constructor
  · intro h v
    rw [← C.left ht (H (s p) v), ← C.left ht (mfderiv IE IW s p v),hh,C.read_section hs hr,h]
  intro h
  apply ContinuousLinearMap.ext
  intro v
  have hv := C.read_section hs hr p v
  rw [h v,hh] at hv
  exact congrArg Prod.snd hv.symm

variable (Ω : Subfibrations.TwoForm E M)
    (hΩ : Subfibrations.Hermitian (baseComplex E M) Ω)
    [MeasurableSpace E] [BorelSpace E] [CompactSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

local notation "vol" => wedgeVolume Ω hΩ
local notation "A" => Graph.Compatible.realization Ω hΩ (C.compatible m hf hs hr H hm hH hL)

/-- Proposition 3.14 for the differential of a section of a submersion.
No connection or frame on the tensor bundle appears among the inputs. -/
theorem integrated :
    ((∫ p, (G).defect Ω hΩ p ∂vol : ℝ) : ℂ) =
      ((∫ p, (A p).primeNorm ∂vol : ℝ) : ℂ) +
      (1/2 : ℂ) * ((∫ p, (A p).total ∂vol : ℝ) : ℂ) +
      ∫ p, inner ℂ (Frame.torsionOperator Ω hΩ (A) p)
        ((G).alpha Ω hΩ p (center p)) ∂vol :=
  (C.compatible m hf hs hr H hm hH hL).integrated Ω hΩ

/-- The gap and the intrinsic horizontal conclusion in Corollary 3.15. -/
theorem gap (hd : Subfibrations.ClosedTwo Ω) {μ : ℝ} (hμ : 0 < μ)
    (hb : ∀ p, Frame.LowerBound (Graph.cotangent Ω hΩ p) μ) (hv : (G).Nonpositive) :
    ((∫ p, (A p).primeNorm ∂vol) + (μ/2) * (∫ p, (G).energy Ω hΩ p ∂vol) ≤
      ∫ p, (G).defect Ω hΩ p ∂vol) ∧
    ((∀ p z, z ∈ (C.e p).target → DifferentiableAt ℂ (C.coeff H p) z) →
      ∀ p (v : E), mfderiv IE IW s p v = H (s p) v) := by
  obtain ⟨h₁,h₂⟩ := (C.compatible m hf hs hr H hm hH hL).gap Ω hΩ hd hμ hb hv
  exact ⟨h₁, fun h p => (C.horizontal_iff m hf hs hr H hm hH hL p).mp (h₂ h p)⟩

end NonlinearBKNMorphism.ChernLu.HomChart.Slices

